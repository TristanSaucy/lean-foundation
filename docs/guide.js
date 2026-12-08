const box = document.querySelector("#q");
if (box) {
  const items = [...document.querySelectorAll("[data-search]")];
  const parts = [...document.querySelectorAll("section.part")];
  const apply = () => {
    const s = box.value.trim().toLowerCase();
    for (const li of items) {
      const hay = (li.dataset.search + " " + li.textContent).toLowerCase();
      li.hidden = s.length > 0 && !hay.includes(s);
    }
    for (const part of parts) {
      part.hidden = ![...part.querySelectorAll("[data-search]")].some((li) => !li.hidden);
    }
  };
  box.addEventListener("input", apply);
}

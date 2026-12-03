<script>
	const L = (globalThis.__log = []);
	const h = (globalThis.__h = (id, mode) => (e) => {
		L.push(id);
		if (mode === 1) e.stopPropagation();
		else if (mode === 2) e.stopImmediatePropagation();
	});
	const nat = (...fs) => (el) => {
		for (const f of fs) el.addEventListener('click', f);
	};
</script>

<div onclick={h(1, 1)} {@attach nat(h(2, 0))} data-target></div>

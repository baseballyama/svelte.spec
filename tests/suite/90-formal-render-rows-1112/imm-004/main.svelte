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

<svelte:window onclick={h(9, 0)} />
<div onclick={h(6, 1)}>
	<div onclick={h(3, 1)} {@attach nat(h(4, 0), h(5, 0))}>
		<div {@attach nat(h(1, 0), h(2, 0))} data-target></div>
	</div>
</div>

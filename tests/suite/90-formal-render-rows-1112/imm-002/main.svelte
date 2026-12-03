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

<svelte:document onclick={h(9, 0)} />
<svelte:window onclick={h(10, 2)} />
<div onclick={h(5, 0)} {@attach nat(h(6, 2))}>
	<div {@attach nat(h(4, 2))}>
		<div onclick={h(1, 0)} {@attach nat(h(2, 2), h(3, 0))} data-target></div>
	</div>
</div>

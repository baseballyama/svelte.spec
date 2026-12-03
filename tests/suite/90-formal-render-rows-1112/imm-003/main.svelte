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

<svelte:document onclick={h(8, 0)} />
<svelte:window onclick={h(9, 0)} />
<div onclick={h(5, 1)} {@attach nat(h(6, 0))}>
	<div onclick={h(2, 0)} {@attach nat(h(3, 0), h(4, 1))}>
		<div {@attach nat(h(1, 0))} data-target></div>
	</div>
</div>

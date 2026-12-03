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

<svelte:body onclick={h(7, 1)} />
<svelte:document onclick={h(8, 0)} />
<svelte:window onclick={h(9, 1)} />
<div onclick={h(4, 0)} {@attach nat(h(5, 0))}>
	<div {@attach nat(h(3, 0))}>
		<div {@attach nat(h(1, 0), h(2, 1))} data-target></div>
	</div>
</div>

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

<svelte:body onclick={h(6, 2)} />
<svelte:window onclick={h(7, 0)} />
<div {@attach nat(h(3, 1))}>
	<div>
		<div {@attach nat(h(1, 1), h(2, 0))} data-target></div>
	</div>
</div>

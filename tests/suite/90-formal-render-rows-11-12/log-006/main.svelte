<script>
	import { on } from 'svelte/events';

	const L = (globalThis.__log = []);
	const h = (globalThis.__h = (id, mode) => (e) => {
		L.push(id);
		if (mode === 1) e.stopPropagation();
		else if (mode === 2) e.stopImmediatePropagation();
	});
	const lis = (...spec) => (el) => {
		const offs = [];
		for (const [kind, capture, f] of spec) {
			if (kind === 'n') el.addEventListener('click', f, capture);
			else offs.push(on(el, 'click', f, { capture }));
		}
		return () => offs.forEach((off) => off());
	};
</script>

<svelte:body onclick={h(7, 2)} />
<button disabled onclick={h(4, 2)} {@attach lis(['m', false, h(5, 0)])}>
	<span onclick={h(1, 1)} onclickcapture={h(2, 1)} {@attach lis(['m', true, h(3, 0)])} data-target></span>
</button>

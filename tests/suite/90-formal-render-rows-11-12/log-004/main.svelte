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

<svelte:document onclick={h(9, 0)} />
<svelte:window onclick={h(10, 0)} />
<button disabled onclick={h(5, 2)} {@attach lis(['n', false, h(6, 0)])}>
	<span onclick={h(2, 0)} onclickcapture={h(3, 0)} {@attach lis(['m', false, h(4, 0)])}>
		<span {@attach lis(['n', true, h(1, 0)])} data-target></span>
	</span>
</button>

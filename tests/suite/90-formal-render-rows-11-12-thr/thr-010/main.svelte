<script>
	import { on } from 'svelte/events';

	const L = (globalThis.__log = []);
	const h = (globalThis.__h = (id, mode, thr = false) => (e) => {
		L.push(id);
		if (mode === 1) e.stopPropagation();
		else if (mode === 2) e.stopImmediatePropagation();
		if (thr) throw Object.assign(new Error('event_test_error'), { code: 'event_test_error' });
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

<svelte:document onclick={h(7, 0, true)} />
<svelte:window onclick={h(8, 0)} />
<button disabled onclick={h(5, 0)} onclickcapture={h(2, 0)} {@attach lis(['m', true, h(3, 1)], ['m', false, h(4, 0)])}>
	<span onclick={h(1, 0)} data-target></span>
</button>

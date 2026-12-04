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
<svelte:window onclick={h(8, 2)} />
<span onclickcapture={h(3, 0)} {@attach lis(['n', false, h(4, 0)], ['n', false, h(5, 0)])}>
	<span {@attach lis(['n', false, h(1, 0)], ['n', false, h(2, 0)])} data-target></span>
</span>

<script>
	import { SvelteDate, SvelteMap, SvelteSet, SvelteURL } from 'svelte/reactivity';

	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});

	const local = $derived.by(() => {
		const m = new SvelteMap();
		m.set(1, 1);
		const s = new SvelteSet();
		s.add(1);
		const d = new SvelteDate(0);
		d.setTime(5);
		const u = new SvelteURL('https://a.com');
		u.pathname = '/b';
		u.searchParams.append('c', 'd');

		// sources that an instance creates lazily, while a nested derived reads it, still belong to the instance
		const n = new SvelteMap([[1, 1]]);
		const n1 = $derived(n.get(1));
		n1;
		n.set(1, 2);
		const o = $state({ a: 1 });
		const oa = $derived(o.a);
		oa;
		o.a = 2;

		return [m.size, s.size, d.getTime(), u.href, n.get(1), o.a].join(' ');
	});
</script>

<output>{local}</output>

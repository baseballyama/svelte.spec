<script>
	import { SvelteMap } from 'svelte/reactivity';
	let n = $state(1);
	let d = $derived.by(() => {
		const o = $state({ a: n });
		o.a = o.a + 10;
		o.b = 5;
		return o.a + o.b;
	});
	let m = $derived.by(() => {
		const map = new SvelteMap();
		map.set('k', n);
		map.set('k', map.get('k') + 1);
		return map.get('k');
	});
</script>

<p>{d} {m}</p>
<button onclick={() => n++}>x</button>

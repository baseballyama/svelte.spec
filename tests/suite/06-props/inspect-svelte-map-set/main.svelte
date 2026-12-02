<script>
	import { SvelteMap, SvelteSet } from 'svelte/reactivity';

	let map = new SvelteMap();
	let set = new SvelteSet();

	$inspect(map).with((type, v) => console.log('map', type, v instanceof Map, [...v]));
	$inspect(set).with((type, v) => console.log('set', type, v instanceof Set, [...v]));
</script>

<button onclick={() => map.set('a', 'b')}>map</button>
<button onclick={() => set.add('a')}>set</button>

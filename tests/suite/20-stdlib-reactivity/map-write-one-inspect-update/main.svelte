<script>
	import { SvelteMap } from 'svelte/reactivity';

	const map = new SvelteMap([['a', 1]]);

	$inspect([...map.keys()].join(), map.size, map.get('b')).with((type, keys, size, b) => {
		console.log(`${type} ${keys} ${size} ${b}`);
	});
</script>

<button onclick={() => map.set('b', 2)}>set</button>
<button onclick={() => map.delete('b')}>delete</button>
<button onclick={() => map.clear()}>clear</button>

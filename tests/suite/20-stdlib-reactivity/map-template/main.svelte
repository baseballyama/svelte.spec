<script>
	import { SvelteMap } from 'svelte/reactivity';

	const map = new SvelteMap([[0, 0]]);
</script>

<button onclick={() => { if (map.has(0)) map.set(0, 1); }}>set if</button>
<button onclick={() => { if (map.get(0) === 1) map.set(0, 0); }}>set if 1</button>
<button onclick={() => map.set(map.size + 1, map.size + 1)}>add</button>
<button onclick={() => map.delete(map.size)}>delete</button>
<button onclick={() => map.clear()}>clear</button>

<output>{#each map as [key, value]}<p>{key}:{value}</p>{/each}</output>

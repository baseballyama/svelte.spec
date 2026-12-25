<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	class Store {
		static items = data.Store.items;
		static t = data.Store.t;
	}
	$: console.log(0, Store.items[0].n);
</script>

{#each Store.items as { n: x, p: { q: y } }}
	<button on:click={() => { y = 25; }}>x</button>
	<i>{s(y)}</i>
	<button on:click={() => { x += 2; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(Store.t)}</i>

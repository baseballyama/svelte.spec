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
</script>

{#each Store.items as x}
	{#each x.items as y}
		<button on:click={() => { y.n = 16; }}>x</button>
		<i>{s(y.n)}</i>
	{/each}
	<i>{s(x.items[0].n)}</i>
{/each}
<i>{s(Store.items[0].t)}</i>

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
		<button on:click={() => { y.n += 4; }}>x</button>
		<i>{s(y.m)}</i>
	{/each}
	<i>{s(x.t)}</i>
{/each}
<i>{s(Store.items[0].t)}</i>

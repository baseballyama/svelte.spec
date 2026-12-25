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
		<button on:click={() => { y.m = 10; }}>x</button>
		<i>{s(y.p.q)}</i>
	{/each}
	<i>{s(x.t)}</i>
{/each}
<i>{s(Store.t)}</i>

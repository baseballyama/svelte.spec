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
	$: console.log(0, Store.t);
</script>

{#each Store.items as x}
	<button on:click={() => { x.p.q += 2; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(Store.items[0].p.q)}</i>

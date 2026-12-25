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
	<input bind:value={x.p.q} />
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(Store.items[0].n)}</i>

<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
</script>

{#each a as { items: x }}
	{#each x as y}
		{#each y.items as z}
			<button on:click={() => { z.n = 12; }}>x</button>
			<i>{s(z.m)}</i>
		{/each}
		<i>{s(y.items[0].n)}</i>
	{/each}
	<i>{s(x[0].items[0].m)}</i>
{/each}
<i>{s(a[0].items[0].items[0].p.q)}</i>

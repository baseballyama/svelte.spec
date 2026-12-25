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
		<button on:click={() => { y.n = 32; }}>x</button>
		<i>{s(y.n)}</i>
	{/each}
	<i>{s(x[0].m)}</i>
{/each}
<i>{s(a[0].items[0].n)}</i>

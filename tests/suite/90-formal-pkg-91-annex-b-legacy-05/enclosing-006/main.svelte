<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	$: console.log(0, a[0].items[0].t);
</script>

{#each a as { items: x0, t: y0 }}
	{#each x0 as { items: x1, t: y1 }}
		{#each x1 as x2}
			<button on:click={() => { x2 += 9; }}>x</button>
			<i>{s(x2)}</i>
		{/each}
		<i>{s(x1[0])}</i>
		<i>{s(y1)}</i>
	{/each}
	<i>{s(x0[0].items[0])}</i>
	<i>{s(y0)}</i>
	<button on:click={() => { x0[0].items[0] = 19; }}>x</button>
{/each}
<i>{s(a[0].t)}</i>

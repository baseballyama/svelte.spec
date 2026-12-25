<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	$: console.log(0, a[0].t);
</script>

{#each a as x0}
	{#each x0.items as { items: x1, t: y1 }}
		{#each x1 as { n: x2, p: { q: y2 } }}
			<button on:click={() => { y2 = 27; }}>x</button>
			<i>{s(y2)}</i>
			<button on:click={() => { x2 += 7; }}>x</button>
			<i>{s(x2)}</i>
		{/each}
		<i>{s(x1[0].m)}</i>
		<i>{s(y1)}</i>
		<button on:click={() => { x1[0].m = 19; }}>x</button>
	{/each}
	<i>{s(x0.items[0].t)}</i>
	<button on:click={() => { x0.t = 24; }}>x</button>
{/each}
<button on:click={() => { a[0].t = 17; }}>x</button>
<i>{s(a[0].items[0].t)}</i>

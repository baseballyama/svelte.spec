<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	$: list = a;
	$: console.log(1, a[0].items[0].t);
	$: console.log(2, list[0].items[0].items[0].p.q);
</script>

{#each list as { items: x0, t: y0 }}
	{#each x0 as { items: x1, t: y1 }}
		{#each x1 as { n: x2, p: { q: y2 } }}
			<button on:click={() => { y2 += 6; }}>x</button>
			<i>{s(y2)}</i>
			<button on:click={() => { x2 += 7; }}>x</button>
			<i>{s(x2)}</i>
		{/each}
		<i>{s(x1[0].n)}</i>
		<i>{s(y1)}</i>
	{/each}
	<i>{s(x0[0].t)}</i>
	<i>{s(y0)}</i>
{/each}
<i>{s(a[0].items[0].t)}</i>
<i>{s(list[0].t)}</i>

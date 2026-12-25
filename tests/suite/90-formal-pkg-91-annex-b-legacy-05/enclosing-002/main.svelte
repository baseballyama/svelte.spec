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
	{#each x0.items as x1}
		{#each x1.items as { n: x2, p: { q: y2 } }}
			<input bind:value={y2} />
			<i>{s(y2)}</i>
			<input bind:value={x2} />
			<i>{s(x2)}</i>
		{/each}
		<i>{s(x1.t)}</i>
		<button on:click={() => { x1.t = 23; }}>x</button>
	{/each}
	<i>{s(x0.t)}</i>
{/each}
<button on:click={() => { a[0].items[0].items[0].n += 5; }}>x</button>
<i>{s(a[0].t)}</i>

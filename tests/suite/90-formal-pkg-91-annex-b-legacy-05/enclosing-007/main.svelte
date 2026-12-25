<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	$: list = a;
	$: console.log(1, a[0].t);
	$: console.log(2, list[0].items[0].m);
</script>

{#each list as { items: x0, t: y0 }}
	{#each x0 as x1}
		<input bind:value={x1.p.q} />
		<i>{s(x1.n)}</i>
	{/each}
	<i>{s(x0[0].n)}</i>
	<i>{s(y0)}</i>
{/each}
<button on:click={() => { a[0].t += 6; }}>x</button>
<i>{s(a[0].items[0].n)}</i>
<i>{s(list[0].items[0].n)}</i>

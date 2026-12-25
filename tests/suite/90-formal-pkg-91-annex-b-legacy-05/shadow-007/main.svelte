<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	let z = data.z;
	const w = data.w;
	$: console.log(0, a[0].t);
	$: console.log(1, z);
	$: console.log(2, w);
</script>

{#each a as w}
	{#each w.items as z}
		<input bind:value={z.n} />
		<i>{s(z.n)}</i>
	{/each}
	<i>{s(w.t)}</i>
{/each}
<button on:click={() => { a[0].t = 33; }}>x</button>
<i>{s(a[0].items[0].p.q)}</i>
<i>{s(z)}</i>
<i>{s(w)}</i>

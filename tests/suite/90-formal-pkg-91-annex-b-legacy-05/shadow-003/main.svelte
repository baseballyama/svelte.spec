<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	let b = data.b;
	let z = data.z;
	const w = data.w;
	$: console.log(0, a[0].t);
	$: console.log(1, b[0].t);
	$: console.log(2, z);
	$: console.log(3, w);
</script>

{#each a as z}
	{#each z.items as b}
		<input bind:value={b.m} />
		<i>{s(b.n)}</i>
	{/each}
	<i>{s(z.items[0].m)}</i>
{/each}
<button on:click={() => { a[0].items[0].p.q += 4; }}>x</button>
<i>{s(a[0].t)}</i>
<i>{s(b[0].t)}</i>
<i>{s(z)}</i>
<i>{s(w)}</i>

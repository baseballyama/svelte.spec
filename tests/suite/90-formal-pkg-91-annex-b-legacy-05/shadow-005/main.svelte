<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	var b = data.b;
	let z = data.z;
	const w = data.w;
	$: console.log(0, a[0].items[0].n);
	$: console.log(1, b[0].items[0].p.q);
	$: console.log(2, z);
	$: console.log(3, w);
</script>

{#each a as z}
	{#each z.items as b}
		<button on:click={() => { b.p.q += 4; }}>x</button>
		<i>{s(b.n)}</i>
	{/each}
	<i>{s(z.items[0].m)}</i>
{/each}
<button on:click={() => { a[0].items[0].p.q = 28; }}>x</button>
<i>{s(a[0].items[0].p.q)}</i>
<i>{s(b[0].t)}</i>
<i>{s(z)}</i>
<i>{s(w)}</i>

<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	var b = data.b;
	let z = data.z;
	const w = data.w;
	$: console.log(0, a[0].t);
	$: console.log(1, b[0].t);
	$: console.log(2, z);
	$: console.log(3, w);
</script>

{#each a as w}
	{#each w.items as w}
		<button on:click={() => { w.n = 25; }}>x</button>
		<i>{s(w.m)}</i>
	{/each}
	<i>{s(w.t)}</i>
{/each}
<button on:click={() => { a[0].items[0].m = 30; }}>x</button>
<i>{s(a[0].items[0].m)}</i>
<i>{s(b[0].items[0].m)}</i>
<i>{s(z)}</i>
<i>{s(w)}</i>

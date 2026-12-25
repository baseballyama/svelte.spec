<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	const b = data.b;
	$: console.log(0, a[0].m);
	$: console.log(1, b[0].p.q);
</script>

{#each b as { n: x = 16, p: { q: y = 26 } }}
	<button on:click={() => { x += 4; }}>x</button>
	<i>{s(x)}</i>
	<button on:click={() => { y += 6; }}>x</button>
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].n)}</i>

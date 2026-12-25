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
	$: console.log(0, a[0].p.q);
	$: console.log(1, b[0].n);
</script>

{#each b as { n: x = 20, p: { q: y = 25 } }}
	<button on:click={() => { x += 1; }}>x</button>
	<i>{s(x)}</i>
	<button on:click={() => { y += 7; }}>x</button>
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].p.q)}</i>

<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	let b = data.b;
	$: console.log(0, a[0].m);
	$: console.log(1, b[0].m);
</script>

{#each b as { n: x, p: { q: y } }}
	<button on:click={() => { y += 4; }}>x</button>
	<i>{s(y)}</i>
	<button on:click={() => { x += 8; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(b[0].n)}</i>

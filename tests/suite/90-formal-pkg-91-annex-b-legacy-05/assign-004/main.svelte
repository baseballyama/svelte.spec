<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	$: console.log(0, a[0].n);
</script>

{#each a as { n: x, p: { q: y } }}
	<button on:click={() => { y += 6; }}>x</button>
	<i>{s(y)}</i>
	<button on:click={() => { x += 9; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].p.q)}</i>

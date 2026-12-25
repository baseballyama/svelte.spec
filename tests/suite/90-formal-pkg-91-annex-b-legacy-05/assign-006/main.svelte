<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	$: console.log(0, a[0].p.q);
</script>

{#each a as { n: x, p: { q: y } }}
	<button on:click={() => { y += 1; }}>x</button>
	<i>{s(y)}</i>
	<button on:click={() => { x += 3; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].p.q)}</i>

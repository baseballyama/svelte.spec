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
	$: console.log(0, a[0].p.q);
	$: console.log(1, b[0].n);
</script>

{#each a as { n: x = 13, p: { q: y = 26 } }}
	<button on:click={() => { x += 8; }}>x</button>
	<i>{s(x)}</i>
	<input bind:value={y} />
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].m)}</i>

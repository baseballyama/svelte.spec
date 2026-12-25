<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	$: console.log(0, a[0].p.q);
</script>

{#each a as { n: x = 20, p: { q: y = 23 } }}
	<button on:click={() => { x += 4; }}>x</button>
	<i>{s(x)}</i>
	<input bind:value={y} />
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].n)}</i>

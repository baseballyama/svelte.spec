<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	$: list = a;
	$: console.log(1, a[0].p.q);
	$: console.log(2, list[0].p.q);
</script>

{#each list as { n: x = 16, p: { q: y = 24 } }}
	<input bind:value={x} />
	<i>{s(x)}</i>
	<button on:click={() => { y = 17; }}>x</button>
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(list[0].n)}</i>

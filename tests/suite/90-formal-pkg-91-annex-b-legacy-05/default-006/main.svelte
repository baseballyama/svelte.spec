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
	$: console.log(1, a[0].m);
	$: console.log(2, list[0].m);
</script>

{#each list as { n: x = 19, p: { q: y = 26 } }}
	<button on:click={() => { x += 3; }}>x</button>
	<i>{s(x)}</i>
	<button on:click={() => { y += 7; }}>x</button>
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(list[0].m)}</i>

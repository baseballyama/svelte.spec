<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	const r = data.r;
	$: console.log(0, a[0].m);
</script>

<button on:click={() => { a = r; }}>x</button>
{#each a as { id, n: x, m: y } (id)}
	<button on:click={() => { x += 8; }}>x</button>
	<i>{s(x)}</i>
	<button on:click={() => { y += 1; }}>x</button>
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(a[1].n)}</i>

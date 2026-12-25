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
	$: console.log(0, a[0]);
</script>

<button on:click={() => { a = r; }}>x</button>
{#each a as x, i (x)}
	<button on:click={() => { x += 3; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0])}</i>
<i>{s(a[2])}</i>

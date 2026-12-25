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
	$: console.log(0, a[0].id);
</script>

<button on:click={() => { a = r; }}>x</button>
{#each a as x (x.id)}
	<button on:click={() => { x.id += 6; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(a[1].n)}</i>

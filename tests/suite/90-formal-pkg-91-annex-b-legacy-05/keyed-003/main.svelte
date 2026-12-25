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
	$: console.log(0, a[0].n);
</script>

<button on:click={() => { a = r; }}>x</button>
{#each a as x (x.id)}
	<input bind:value={x.m} />
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(a[2].n)}</i>

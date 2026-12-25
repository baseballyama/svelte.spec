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
	$: list = a;
	$: console.log(1, a[0].n);
	$: console.log(2, list[0].n);
</script>

<button on:click={() => { a = r; }}>x</button>
{#each list as x (x.id)}
	<button on:click={() => { x.m += 6; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(list[0].n)}</i>
<i>{s(a[2].n)}</i>

<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	var b = data.b;
	$: console.log(0, a[0].n);
	$: console.log(1, b[0].m);
</script>

{#each a as x}
	<button on:click={() => { x.n += 2; }}>x</button>
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].p.q)}</i>

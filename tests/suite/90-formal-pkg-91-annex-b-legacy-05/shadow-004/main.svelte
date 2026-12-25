<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	const b = data.b;
	function pick(a, b) {
		return b;
	}
	$: console.log(0, a[0].n);
	$: console.log(1, b[0].m);
</script>

{#each pick(a, b) as b}
	<button on:click={() => { b.m += 8; }}>x</button>
	<i>{s(b.n)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].n)}</i>

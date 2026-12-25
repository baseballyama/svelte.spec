<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	function pick(a, b) {
		return a;
	}
	$: console.log(0, a[0].m);
</script>

{#each pick(a, a) as x}
	<button on:click={() => { x.m += 8; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].n)}</i>

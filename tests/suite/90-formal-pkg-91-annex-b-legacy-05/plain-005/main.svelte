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
	$: console.log(0, a[0].n);
</script>

{#each pick(a, a) as x}
	<button on:click={() => { x.m += 4; }}>x</button>
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].m)}</i>

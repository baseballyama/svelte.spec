<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { a } from './data.js';
	$: console.log(0, a[0].m);
</script>

{#each a as x}
	<button on:click={() => { x.m += 3; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].n)}</i>

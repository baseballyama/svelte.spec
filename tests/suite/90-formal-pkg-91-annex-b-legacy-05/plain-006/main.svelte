<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { a } from './data.js';
	$: console.log(0, a[0].n);
</script>

{#each a as x}
	<button on:click={() => { x.p.q += 2; }}>x</button>
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].p.q)}</i>

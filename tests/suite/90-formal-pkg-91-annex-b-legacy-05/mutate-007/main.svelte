<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	$: console.log(0, a[0].p.q);
</script>

{#each a as x}
	<button on:click={() => { x.m += 1; }}>x</button>
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].m)}</i>

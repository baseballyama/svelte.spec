<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	$: console.log(0, a[0].p.q);
</script>

{#each a as x}
	<button on:click={() => { x.p.q += 9; }}>x</button>
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].n)}</i>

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
	<button on:click={() => { x.n = 26; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].p.q)}</i>

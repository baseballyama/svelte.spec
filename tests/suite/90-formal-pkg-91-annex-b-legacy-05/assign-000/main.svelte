<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	var b = data.b;
	$: console.log(0, a[0]);
	$: console.log(1, b[0]);
</script>

{#each b as x}
	<button on:click={() => { x = 20; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0])}</i>
<i>{s(b[0])}</i>

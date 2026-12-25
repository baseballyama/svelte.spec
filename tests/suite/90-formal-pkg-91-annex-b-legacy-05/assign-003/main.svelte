<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	$: console.log(0, a[0]);
</script>

{#each a as x}
	<button on:click={() => { x += 7; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0])}</i>

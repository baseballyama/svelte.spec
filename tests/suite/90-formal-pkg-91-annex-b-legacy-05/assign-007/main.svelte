<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	let b = data.b;
	function pick(a, b) {
		return a;
	}
	$: console.log(0, a[0]);
	$: console.log(1, b[0]);
</script>

{#each pick(a, b) as x}
	<button on:click={() => { x = 25; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0])}</i>
<i>{s(b[0])}</i>

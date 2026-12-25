<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	$: console.log(0, a[0].n);
</script>

{#each a as a}
	<button on:click={() => { a.m += 3; }}>x</button>
	<i>{s(a.m)}</i>
{/each}
<i>{s(a[0].m)}</i>

<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	let list;
	$: list = a;
	$: console.log(1, a[0].m);
	$: console.log(2, list[0].m);
</script>

{#each list as x}
	<button on:click={() => { x.p.q += 1; }}>x</button>
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(list[0].n)}</i>

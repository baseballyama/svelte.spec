<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	let list;
	$: list = a;
	$: console.log(1, a[0].m);
	$: console.log(2, list[0].p.q);
</script>

{#each list as x}
	<button on:click={() => { x.m += 2; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(list[0].p.q)}</i>

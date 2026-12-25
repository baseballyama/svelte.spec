<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	$: mid = a;
	$: list = mid;
	$: console.log(2, a[0].p.q);
	$: console.log(3, mid[0].p.q);
	$: console.log(4, list[0].n);
</script>

{#each list as x}
	<button on:click={() => { x.m += 6; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(mid[0].n)}</i>
<i>{s(list[0].m)}</i>

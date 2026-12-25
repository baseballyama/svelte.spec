<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	const b = data.b;
	function pick(a, b) {
		return a;
	}
	$: list = a;
	$: mid = pick(a, b);
	$: list = mid;
	$: console.log(3, a[0].n);
	$: console.log(4, b[0].m);
	$: console.log(5, list[0].p.q);
	$: console.log(6, mid[0].n);
</script>

{#each list as x}
	<button on:click={() => { x.n = 35; }}>x</button>
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].p.q)}</i>
<i>{s(list[0].m)}</i>
<i>{s(mid[0].p.q)}</i>

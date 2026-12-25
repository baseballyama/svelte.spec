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
	$: list = a;
	$: mid = b;
	$: list = mid;
	$: console.log(3, a[0].m);
	$: console.log(4, b[0].m);
	$: console.log(5, list[0].n);
	$: console.log(6, mid[0].m);
</script>

{#each list as x}
	<button on:click={() => { x.p.q = 16; }}>x</button>
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(b[0].p.q)}</i>
<i>{s(list[0].p.q)}</i>
<i>{s(mid[0].n)}</i>

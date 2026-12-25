<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	let b = data.b;
	const pick = (a, b) => a;
	$: list = a;
	$: mid = pick(a, b);
	$: list = mid;
	$: console.log(3, a[0].n);
	$: console.log(4, b[0].n);
	$: console.log(5, list[0].n);
	$: console.log(6, mid[0].p.q);
</script>

{#each list as x}
	<button on:click={() => { x.p.q += 3; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(b[0].n)}</i>
<i>{s(list[0].n)}</i>
<i>{s(mid[0].n)}</i>

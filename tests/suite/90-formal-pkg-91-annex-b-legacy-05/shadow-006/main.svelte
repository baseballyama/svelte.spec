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
	const pick = (a, b) => b;
	$: console.log(0, a[0].m);
	$: console.log(1, b[0].p.q);
</script>

{#each pick(a, b) as b}
	<button on:click={() => { b.p.q += 6; }}>x</button>
	<i>{s(b.n)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].m)}</i>

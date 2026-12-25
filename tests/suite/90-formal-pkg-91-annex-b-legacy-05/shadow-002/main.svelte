<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	var b = data.b;
	const pick = (a, b) => b;
	$: console.log(0, a[0].n);
	$: console.log(1, b[0].m);
</script>

{#each pick(a, b) as a}
	<input bind:value={a.n} />
	<i>{s(a.m)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].n)}</i>

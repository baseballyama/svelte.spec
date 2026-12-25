<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	const b = data.b;
	const pick = (a, b) => a;
	$: console.log(0, a[0].p.q);
	$: console.log(1, b[0].n);
</script>

{#each pick(a, b) as { n: x, p: { q: y } }}
	<input bind:value={y} />
	<i>{s(y)}</i>
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].n)}</i>

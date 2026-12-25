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
	$: console.log(0, a[0].p.q);
	$: console.log(1, b[0].n);
</script>

{#each a as { n: x, p: { q: y } }}
	<input bind:value={y} />
	<i>{s(y)}</i>
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].p.q)}</i>

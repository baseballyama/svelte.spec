<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	$: console.log(0, a[0].n);
</script>

{#each a as { n: x, p: { q: y } }}
	<input bind:value={y} />
	<i>{s(y)}</i>
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].m)}</i>

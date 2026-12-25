<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	$: console.log(0, a[0].m);
</script>

{#each a as { n: x = 13, p: { q: y } }}
	<input bind:value={x} />
	<i>{s(x)}</i>
	<i>{s(y)}</i>
{/each}
<i>{s(a[0].m)}</i>

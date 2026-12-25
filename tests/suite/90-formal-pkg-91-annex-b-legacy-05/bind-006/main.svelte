<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	$: console.log(0, a[0].m);
</script>

{#each a as x}
	<input bind:value={x.n} />
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].m)}</i>

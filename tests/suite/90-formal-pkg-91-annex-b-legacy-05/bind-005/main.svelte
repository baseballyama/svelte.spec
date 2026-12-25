<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	let b = data.b;
	$: console.log(0, a[0].n);
	$: console.log(1, b[0].m);
</script>

{#each b as x}
	<input bind:value={x.p.q} />
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].n)}</i>

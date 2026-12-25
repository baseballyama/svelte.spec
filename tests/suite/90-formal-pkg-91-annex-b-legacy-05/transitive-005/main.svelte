<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	var b = data.b;
	$: list = b;
	$: console.log(1, a[0].p.q);
	$: console.log(2, b[0].n);
	$: console.log(3, list[0].n);
</script>

{#each list as x}
	<input bind:value={x.p.q} />
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].p.q)}</i>
<i>{s(list[0].p.q)}</i>

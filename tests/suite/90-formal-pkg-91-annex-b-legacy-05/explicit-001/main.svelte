<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	let list;
	$: { list = a; }
	$: console.log(1, a[0].n);
	$: console.log(2, list[0].n);
</script>

{#each list as x}
	<input bind:value={x.n} />
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(list[0].n)}</i>

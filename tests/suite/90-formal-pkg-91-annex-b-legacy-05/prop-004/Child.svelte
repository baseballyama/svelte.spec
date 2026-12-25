<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	export let b;
	function pick(a, b) {
		return b;
	}
	$: console.log(0, a[0].n);
	$: console.log(1, b[0].m);
</script>

{#each pick(a, b) as x}
	<input bind:value={x.n} />
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].n)}</i>

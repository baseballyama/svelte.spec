<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	$: console.log(0, a[0].m);
</script>

{#each a as x}
	<button on:click={() => { x.n += 5; }}>x</button>
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].p.q)}</i>

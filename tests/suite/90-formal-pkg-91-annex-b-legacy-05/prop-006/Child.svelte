<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	$: console.log(0, a[0].p.q);
</script>

{#each a as { n: x, p: { q: y } }}
	<button on:click={() => { y += 3; }}>x</button>
	<i>{s(y)}</i>
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].p.q)}</i>

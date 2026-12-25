<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	export let b;
	$: list = a;
	$: console.log(1, a[0].m);
	$: console.log(2, b[0].m);
	$: console.log(3, list[0].m);
</script>

{#each list as { n: x, p: { q: y } }}
	<input bind:value={y} />
	<i>{s(y)}</i>
	<button on:click={() => { x += 7; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].m)}</i>
<i>{s(list[0].m)}</i>

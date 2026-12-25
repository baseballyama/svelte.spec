<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	export let b;
	$: list = b;
	$: console.log(1, a[0].n);
	$: console.log(2, b[0].n);
	$: console.log(3, list[0].n);
</script>

{#each list as { n: x, p: { q: y } }}
	<button on:click={() => { y = 40; }}>x</button>
	<i>{s(y)}</i>
	<button on:click={() => { x += 7; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].n)}</i>
<i>{s(list[0].n)}</i>

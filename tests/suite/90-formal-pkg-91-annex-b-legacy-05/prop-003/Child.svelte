<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	export let b;
	const pick = (a, b) => a;
	$: list = pick(a, b);
	$: console.log(1, a[0].n);
	$: console.log(2, b[0].m);
	$: console.log(3, list[0].n);
</script>

{#each list as { n: x, p: { q: y } }}
	<button on:click={() => { y += 7; }}>x</button>
	<i>{s(y)}</i>
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(b[0].m)}</i>
<i>{s(list[0].p.q)}</i>

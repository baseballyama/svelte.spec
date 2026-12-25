<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	export let b;
	const pick = (a, b) => b;
	$: list = pick(a, b);
	$: console.log(1, a[0].p.q);
	$: console.log(2, b[0].m);
	$: console.log(3, list[0].p.q);
</script>

{#each list as { n: x, p: { q: y } }}
	<input bind:value={y} />
	<i>{s(y)}</i>
	<button on:click={() => { x += 9; }}>x</button>
	<i>{s(x)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].n)}</i>
<i>{s(list[0].m)}</i>

<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	export let a;
	$: list = a;
	$: console.log(1, a[0]);
	$: console.log(2, list[0]);
</script>

{#each list as x}
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0])}</i>
<i>{s(list[0])}</i>

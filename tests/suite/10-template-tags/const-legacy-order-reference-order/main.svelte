<script>
	function log(n, v) {
		console.log(n);
		return v;
	}
	let list = [1];
</script>

{#each list as item}
	{@const a = log('a', b + c)}
	{@const c = log('c', 1)}
	{@const b = log('b', 2)}
	<p>{a}</p>
{/each}

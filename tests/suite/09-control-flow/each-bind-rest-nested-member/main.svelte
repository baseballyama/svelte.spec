<script>
	let items = $state([['a', ['b', { v: 'c' }]]]);
</script>

{#each items as [first, ...[second, third]]}<input bind:value={third.v} />{/each}

<script>
	let items = $state(['a', 'b']);
</script>

<button onclick={() => items.push('a')}>add</button>
{#each items as item (item)}<span>{item}</span>{/each}

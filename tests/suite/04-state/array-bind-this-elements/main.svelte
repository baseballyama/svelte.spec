<script>
	let values = $state(['foo', 'bar', 'baz']);
	let elements = $state([]);
</script>

{#each values as value, i}
	<input bind:this={elements[i]} bind:value={values[i]} />
{/each}

<div>{elements.length}</div>

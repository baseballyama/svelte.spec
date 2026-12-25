<script>
	// the empty effect gives the component a context (state.unsafe-mutation.mode)
	$effect(() => {});
	let { box } = $props();
</script>

<!-- a member access: the block effect itself evaluates the getter -->
{#if box.value}yes{/if}

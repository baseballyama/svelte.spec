<svelte:options runes />

<script>
	const s = undefined;
</script>

<svelte:boundary onerror={(e) => console.log(e instanceof Error)}>
	<div>{@render s()}</div>
</svelte:boundary>

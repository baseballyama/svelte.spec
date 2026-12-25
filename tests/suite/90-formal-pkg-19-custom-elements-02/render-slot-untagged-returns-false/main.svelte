<svelte:options customElement={{}} />
<script>
	let { a } = $props();
</script>

{#if a}<p>{@render a()}</p>{/if}
<slot />

<svelte:options customElement={null} />
<script>
	let { a } = $props();
</script>

{#if a}<p>{@render a()}</p>{/if}
<slot />

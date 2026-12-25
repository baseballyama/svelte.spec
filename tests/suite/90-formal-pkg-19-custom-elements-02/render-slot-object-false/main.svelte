<svelte:options customElement={{ tag: 'ce-f-p1902-static' }} />
<script>
	let { a } = $props();
</script>

{#if a}<p>{@render a()}</p>{/if}
<slot />

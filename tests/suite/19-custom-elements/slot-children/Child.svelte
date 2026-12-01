<svelte:options customElement="ce-t-slot-children" />

<script>
	let { children } = $props();
</script>

{#if children}<p>has children</p>{@render children()}{/if}
<div><slot /></div>

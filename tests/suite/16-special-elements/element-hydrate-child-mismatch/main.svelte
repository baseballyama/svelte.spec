<script>
	let tag = $state('div');
</script>

<!-- $effect.tracking() is false during server rendering and true in a template effect on the client -->
<svelte:element this={tag}>
	{#if $effect.tracking()}<p>client</p>{:else}<span>server</span>{/if}
</svelte:element>
<p id="after">after</p>

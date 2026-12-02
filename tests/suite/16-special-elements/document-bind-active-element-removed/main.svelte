<script>
	let active = $state(null);
	let show = $state(true);
</script>

<svelte:document bind:activeElement={active} />
{#if show}<button onclick={() => (show = false)}>hide</button>{/if}
<output>{active?.localName ?? 'none'}</output>

<script>
	let Late = $state.raw(null);
</script>

<p onclick={async () => (Late = (await import('./Late.svelte')).default)}>show</p>
{#if Late}<Late />{/if}

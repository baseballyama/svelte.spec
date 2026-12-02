<script>
	let tag = $state("details");
	let open = $state(false);
</script>

<svelte:element this={tag} bind:open></svelte:element>

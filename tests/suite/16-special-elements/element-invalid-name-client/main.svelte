<script>
	let tag = $state('a b');
</script>

<svelte:boundary onerror={(e) => console.log(e.name)}>
	<svelte:element this={tag} />
</svelte:boundary>

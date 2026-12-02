<script>
	let tag = $state('div');
	let a = $state(false);
	let b = $state(false);
</script>

<svelte:element this={tag} bind:focused={a} bind:focused={b}></svelte:element>

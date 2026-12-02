<script>
	function f() {}
	let tag = $state('div');
</script>

<svelte:element this={tag} out:f out:f|global></svelte:element>

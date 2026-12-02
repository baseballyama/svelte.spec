<script>
	function f() {}
	let tag = $state('div');
</script>

<svelte:element this={tag} in:f transition:f></svelte:element>

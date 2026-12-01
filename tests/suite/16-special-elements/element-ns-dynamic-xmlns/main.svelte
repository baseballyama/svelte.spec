<script>
	let ns = $state('http://www.w3.org/2000/svg');
	let tag = $state('g');
</script>

<svelte:element this={tag} xmlns={ns} />
<svelte:element this={'p'} xmlns={null} />

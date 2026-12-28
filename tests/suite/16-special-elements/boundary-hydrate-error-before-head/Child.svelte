<script>
	$effect.pre(() => {
		throw new Error('oops');
	});
</script>

<svelte:head><meta name="spec-child" /></svelte:head>
<b>content</b>

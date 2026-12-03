<svelte:options runes />
<script>
	let foo = $state('div');
</script>

<svelte:element this={foo} class="{foo}"></svelte:element>

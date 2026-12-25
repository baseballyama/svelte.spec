<script>
	let tag = 'div';
	let a, b = {};
</script>

<svelte:element this={tag} bind:this={a} />
<svelte:element bind:this={b.c} class="a" this={tag} />

<script>
	let tag = 'div';
	let a = $state(), b = $state({});
</script>

<svelte:element this={tag} bind:this={a} />
<svelte:element bind:this={b.c} class="a" this={tag} />

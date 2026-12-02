<script>
	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}

	let element = $state('div');
	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>toggle</button>

{#if show}
	<svelte:element this={element} transition:fade>DIV</svelte:element>
{/if}

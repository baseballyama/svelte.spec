<script>
	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}

	let show = $state(true);
</script>

<h1>Outside</h1>

{#if show}
	<button onclick={() => (show = false)} transition:fade|global>Hide</button>
{/if}

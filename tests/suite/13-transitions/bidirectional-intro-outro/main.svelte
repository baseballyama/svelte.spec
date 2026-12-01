<script>
	let visible = $state(false);

	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:fade>hello</p>
	<span>no transition</span>
{/if}

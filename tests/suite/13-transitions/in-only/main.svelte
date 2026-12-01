<script>
	let visible = $state(false);

	function grow(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:grow>hello</p>
{/if}

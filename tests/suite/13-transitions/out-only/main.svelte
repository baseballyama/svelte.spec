<script>
	let visible = $state(false);

	function shrink(node) {
		console.log('shrink');
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p out:shrink>hello</p>
{/if}

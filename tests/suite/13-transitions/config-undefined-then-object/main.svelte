<script>
	let show = $state(false);
	let animate = $state(false);

	function maybe(node, animate) {
		if (animate) return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (show = !show)}>show</button>
<button onclick={() => (animate = !animate)}>animate</button>

{#if show}
	<h1 transition:maybe={animate}>Hello</h1>
{/if}

<script>
	let visible = $state(false);

	function t(node) {
		return {
			duration: 100,
			css: (t) => ` margin-left : ${t * 100}px;background-color:red; float: left;; opacity: 0.5`
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:t></p>
{/if}

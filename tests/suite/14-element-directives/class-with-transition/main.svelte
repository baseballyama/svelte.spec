<script>
	let open = $state(false);
	let border = $state(true);
	function grow(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (open = !open)}>toggle</button>
<button onclick={() => (border = !border)}>border</button>
{#if open}
	<p class="red" class:border transition:grow>bar</p>
{/if}

<script>
	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<svg>{@html '<circle cx="200" cy="500" r="200"></circle>'}</svg>
{/if}

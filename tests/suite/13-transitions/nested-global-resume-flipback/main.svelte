<script>
	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}

	let fetching = $state(false);
	let shown = $state(true);
</script>

<button onclick={() => (shown = !shown)}>toggle</button>
<button onclick={() => (fetching = !fetching)}>fetch</button>

{#if fetching}
	<p>loading</p>
{:else}
	<div transition:fade>
		{#if shown}
			<div class="red" transition:fade|global>red</div>
		{/if}
	</div>
{/if}

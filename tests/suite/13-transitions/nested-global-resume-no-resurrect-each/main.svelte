<script>
	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}

	let fetching = $state(false);
	let items = $state(['a', 'b', 'c']);
</script>

<button onclick={() => (items = items.filter((i) => i !== 'b'))}>remove</button>
<button onclick={() => (fetching = !fetching)}>fetch</button>

{#if fetching}
	<p>loading</p>
{:else}
	<div transition:fade>
		{#each items as item (item)}
			<div class="item" transition:fade|global>{item}</div>
		{/each}
	</div>
{/if}

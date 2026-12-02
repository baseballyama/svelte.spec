<script>
	function fade(node) {
		return { duration: 100 };
	}

	let data = $state({ id: 1 });
</script>

<button onclick={() => (data = null)}>clear</button>

{#if data}
	{#key data?.id}
		<p transition:fade|global>keyed</p>
	{/key}

	{#if data.id}
		<p>sibling</p>
	{/if}
{/if}

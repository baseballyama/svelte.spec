<script>
	function t(node) {
		console.log('called');
		return { duration: 100 };
	}

	let showText = $state(false);
	let show = $state(true);
</script>

<button onclick={() => (showText = !showText)}>toggle</button>

{#if showText}
	{#if show}
		<div transition:t>text</div>
	{/if}
{/if}

<script>
	let show = $state(false);

	await new Promise((r) => setTimeout(r));

	function custom(_, value) {
		console.log(value);
		return { duration: 0 };
	}

	let params = $state('ready');
</script>

<button onclick={() => (show = true)}>show</button>

{#if show}
	<div transition:custom={params}></div>
{/if}

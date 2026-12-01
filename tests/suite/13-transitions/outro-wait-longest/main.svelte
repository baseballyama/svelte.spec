<script>
	let show = $state(true);

	function t(node, { duration }) {
		return { duration };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>

{#if show}
	<p out:t={{ duration: 50 }}></p>
	<div>
		{#if true}
			<span out:t|global={{ duration: 150 }}></span>
		{/if}
	</div>
	<i transition:t={{ duration: 100 }}></i>
{/if}

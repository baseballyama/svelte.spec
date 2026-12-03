<script>
	let show = $state(true);
	let reset;
	function fail() {
		console.log('render');
		throw new Error('x');
	}
</script>

{#if show}
	<svelte:boundary onerror={(e, r) => (reset = r)}>
		{fail()}
		{#snippet failed()}<p>failed</p>{/snippet}
	</svelte:boundary>
{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => reset()}>reset</button>

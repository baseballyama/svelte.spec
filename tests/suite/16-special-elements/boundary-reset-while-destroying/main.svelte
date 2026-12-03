<script>
	let show = $state(true);

	function track() {
		console.log('render');
		return '';
	}

	function fail() {
		throw new Error('x');
	}

	function reset_on_destroy(node, reset) {
		return {
			destroy() {
				console.log('destroy');
				reset();
			}
		};
	}
</script>

{#if show}
	<svelte:boundary onerror={() => console.log('onerror')}>
		{track()}
		{fail()}
		{#snippet failed(e, reset)}<p use:reset_on_destroy={reset}>failed</p>{/snippet}
	</svelte:boundary>
{/if}
<button onclick={() => (show = false)}>hide</button>

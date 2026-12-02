<script>
	let show = $state(true);
	let must_throw = $state(false);
	function throw_error() {
		throw new Error('boom');
	}
</script>

<button onclick={() => (must_throw = true)}>error</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
		<p>{must_throw ? throw_error() : 'content'}</p>
		{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
	</svelte:boundary>
{/if}

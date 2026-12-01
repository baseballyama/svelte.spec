<script>
	import Thrower from './Thrower.svelte';
	function fail() {
		throw new Error('in failed');
	}
</script>

<svelte:boundary onerror={(e) => console.log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => console.log('inner ' + e.message)}>
		<Thrower />
		{#snippet failed()}<p>{fail()}</p>{/snippet}
	</svelte:boundary>
	{#snippet failed(e)}<p>outer failed: {e.message}</p>{/snippet}
</svelte:boundary>

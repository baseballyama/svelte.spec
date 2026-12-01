<script>
	import Thrower from './Thrower.svelte';
</script>

<svelte:boundary>
	<Thrower />
	{#snippet failed(error)}<p>{error}</p>{/snippet}
</svelte:boundary>

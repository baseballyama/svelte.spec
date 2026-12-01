<script>
	import Thrower from './Thrower.svelte';
</script>

<svelte:boundary>
	<Thrower />
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<p>after</p>

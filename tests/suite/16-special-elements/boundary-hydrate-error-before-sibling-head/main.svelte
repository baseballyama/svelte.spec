<script>
	import Throws from './Throws.svelte';
	import Head from './Head.svelte';
</script>

<svelte:boundary>
	<Throws />
	<Head />
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>

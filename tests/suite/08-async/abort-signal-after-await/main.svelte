<script>
	import { getAbortSignal } from 'svelte';
</script>

<svelte:boundary>
	<p>{(await Promise.resolve(true)) && getAbortSignal()}</p>

	{#snippet failed(error)}
		<p>failed</p>
	{/snippet}
</svelte:boundary>

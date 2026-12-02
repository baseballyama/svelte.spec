<script>
	import { getContext } from 'svelte';
	let { error } = $props();
	const context = getContext('key');
</script>

{#if error}
	<p>caught: {error} ({context})</p>
{:else}
	{(() => {
		throw 'catch me';
	})()}
{/if}

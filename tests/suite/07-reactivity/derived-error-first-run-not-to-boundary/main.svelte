<script>
	import Child from './Child.svelte';
	let show = $state(false);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<Child />
	{#if show}
		<!-- created after the boundary has completed its first run -->
		<Child />
	{/if}
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => (show = true)}>show</button>

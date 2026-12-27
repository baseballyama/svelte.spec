<script>
	import Child from './Child.svelte';
	let app;
	export const fail = () => app.fail();
</script>

<svelte:boundary onerror={(e) => console.log('outer', e.message)}>
	<Child bind:this={app} />
	{#snippet failed()}outer failed{/snippet}
</svelte:boundary>

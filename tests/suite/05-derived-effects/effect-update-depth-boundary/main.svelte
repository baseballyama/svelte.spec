<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary onerror={() => console.log('onerror')}>
	<Child />
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>

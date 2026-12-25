<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary onerror={(error) => console.log(`onerror ${error.message}`)}>
	<Child />

	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<Child />

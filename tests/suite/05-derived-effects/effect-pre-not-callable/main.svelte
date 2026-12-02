<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary onerror={(e) => console.log(e instanceof TypeError)}>
	<Child />
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>

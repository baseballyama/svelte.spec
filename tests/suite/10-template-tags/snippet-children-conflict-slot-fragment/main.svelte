<script>
	import Child from './Child.svelte';
</script>

<Child>
	<svelte:fragment slot="x">a</svelte:fragment>
	{#snippet children()}b{/snippet}
</Child>

<script>
	import Child from './Child.svelte';
</script>

<Child>
	<svelte:fragment slot="default">value</svelte:fragment>
	<p>value</p>
</Child>

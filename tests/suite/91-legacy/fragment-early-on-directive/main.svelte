<script>
	import Child from './Child.svelte';
</script>

<Child>
	<svelte:fragment slot="a" on:click={() => {}}>x</svelte:fragment>
</Child>

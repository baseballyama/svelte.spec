<script>
	import Child from './Child.svelte';
</script>

<svelte:component this={Child} on:ping|self={() => {}} />

<script>
	import Child from './Child.svelte';
</script>

<svelte:component this={Child} on:ping|once={() => console.log('ping')} />

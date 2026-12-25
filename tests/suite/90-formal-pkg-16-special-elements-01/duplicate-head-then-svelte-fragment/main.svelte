<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:head />
<Child><svelte:fragment><svelte:head /></svelte:fragment></Child>

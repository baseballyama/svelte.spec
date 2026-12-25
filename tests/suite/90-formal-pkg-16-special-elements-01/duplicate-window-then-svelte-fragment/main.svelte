<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:window />
<Child><svelte:fragment><svelte:window /></svelte:fragment></Child>

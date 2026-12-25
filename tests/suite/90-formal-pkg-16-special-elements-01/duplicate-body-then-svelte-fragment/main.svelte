<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:body />
<Child><svelte:fragment><svelte:body /></svelte:fragment></Child>

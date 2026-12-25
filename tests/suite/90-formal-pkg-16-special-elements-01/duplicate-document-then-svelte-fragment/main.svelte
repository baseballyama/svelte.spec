<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:document />
<Child><svelte:fragment><svelte:document /></svelte:fragment></Child>

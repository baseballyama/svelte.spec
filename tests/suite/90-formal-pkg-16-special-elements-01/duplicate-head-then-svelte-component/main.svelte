<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:head />
<svelte:component this={Child}><svelte:head /></svelte:component>

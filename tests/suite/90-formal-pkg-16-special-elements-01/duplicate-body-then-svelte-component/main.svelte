<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:body />
<svelte:component this={Child}><svelte:body /></svelte:component>

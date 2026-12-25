<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:document />
<svelte:component this={Child}><svelte:document /></svelte:component>

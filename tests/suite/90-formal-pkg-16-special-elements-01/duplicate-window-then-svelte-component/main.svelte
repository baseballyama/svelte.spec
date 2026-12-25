<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:window />
<svelte:component this={Child}><svelte:window /></svelte:component>

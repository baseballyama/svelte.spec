<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:window />
{#await promise}a{:catch e}<svelte:window />{e}{/await}

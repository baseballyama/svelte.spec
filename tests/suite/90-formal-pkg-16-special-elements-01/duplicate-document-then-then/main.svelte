<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:document />
{#await promise}a{:then v}<svelte:document />{v}{/await}

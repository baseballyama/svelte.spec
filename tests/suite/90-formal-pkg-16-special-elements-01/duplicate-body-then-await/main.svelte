<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:body />
{#await promise}<svelte:body />{:then v}{v}{/await}

<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:head />
{#await promise}<svelte:head />{:then v}{v}{/await}

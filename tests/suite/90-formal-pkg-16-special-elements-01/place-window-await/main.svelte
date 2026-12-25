<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

{#await promise}<svelte:window />{:then v}{v}{/await}

<script>
	import Child from './Child.svelte';
	let row = 1;
</script>

<Child {row}>
	{#snippet row()}x{/snippet}
</Child>

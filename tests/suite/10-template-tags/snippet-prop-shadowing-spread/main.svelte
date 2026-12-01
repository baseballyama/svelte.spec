<script>
	import Child from './Child.svelte';
	let rest = { row: 1 };
</script>

<Child {...rest}>
	{#snippet row()}x{/snippet}
</Child>

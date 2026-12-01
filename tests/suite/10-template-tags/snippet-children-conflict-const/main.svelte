<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const q = 1}
	{#snippet children()}{q}{/snippet}
</Child>

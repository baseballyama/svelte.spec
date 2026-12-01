<script>
	import Child from './Child.svelte';
</script>

<Child>
	{#snippet item(props)}[{props.x}]{/snippet}
	{#snippet children()}kids{/snippet}
</Child>

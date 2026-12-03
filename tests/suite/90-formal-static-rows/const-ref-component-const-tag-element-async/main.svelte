<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const x = 1}
	{x}
	{#snippet prop()}<span>{x}</span>{/snippet}
</Child>

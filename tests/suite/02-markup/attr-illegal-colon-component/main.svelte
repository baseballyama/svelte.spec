<script>
	import Child from './Child.svelte';
</script>

<Child foo:bar="1" />
<Child xml:a="1" xmlns:b="1" xlink:c="1" />
{#if false}
	<svelte:self foo:bar="1" />
{/if}

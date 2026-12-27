<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

{#snippet item()}snippet{/snippet}<Child item={item} /><Child {item}>{#snippet other()}o{/snippet}</Child><Child children={item} /><Child>{#snippet item()}child{/snippet}</Child>

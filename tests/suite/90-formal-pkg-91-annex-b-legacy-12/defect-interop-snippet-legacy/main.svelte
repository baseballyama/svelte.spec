<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child>{#snippet item(props)}{props.v}{/snippet}</Child>

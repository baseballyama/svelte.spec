<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child><p slot="default" let:v>{v}</p></Child>

<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	import Inner from './Inner.svelte';
</script>

<Child let:v let:o>{v}{o.n}<Inner let:v>{v}{o.n}</Inner></Child>

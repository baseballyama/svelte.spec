<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
</script>

<Child let:v>{v}</Child><Leaf let:v>
</Leaf>

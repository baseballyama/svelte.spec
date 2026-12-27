<svelte:options runes={true} />

<script>
	import Leaf from './Leaf.svelte';
	let { children } = $props();
</script>

<Leaf {children} />

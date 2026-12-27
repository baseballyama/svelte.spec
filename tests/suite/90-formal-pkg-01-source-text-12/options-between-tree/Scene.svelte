<script>
	import Child from './Child.svelte';
	let { v } = $props();
</script>a{v}<svelte:options runes={true} />b <i>c</i> <Child />
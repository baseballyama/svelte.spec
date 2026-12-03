<script>
	import Comp from './Comp.svelte';
	let { x } = $props();
</script>

<svelte:element this="div" title="{x}">y</svelte:element>

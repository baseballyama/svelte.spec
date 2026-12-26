<svelte:options customRenderer="./renderer.js" />
<script>
	import { createClassComponent } from 'svelte/legacy';
	let { component, target } = $props();
	$effect(() => {
		createClassComponent({ component, target });
	});
</script>
<box></box>

<svelte:options customRenderer="./renderer.js" />
<script>
	import { mount } from 'svelte';
	let { component, target } = $props();
	$effect(() => {
		mount(component, { target });
	});
</script>
<box></box>

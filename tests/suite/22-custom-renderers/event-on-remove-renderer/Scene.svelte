<svelte:options customRenderer="./renderer.js" />
<script>
	import { on } from 'svelte/events';
	let { offs } = $props();
	const action = (element) => {
		offs.push(on(element, 'foo', () => {}, { capture: true }));
	};
</script>
<box use:action></box>

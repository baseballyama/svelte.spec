<script>
	import { onMount } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let source;
	let container;
	onMount(() => {
		container.innerHTML = source.innerHTML;
		const c = createClassComponent({ component: Child, target: container, props: { n: 0 }, hydrate: true });
		console.log(container.querySelectorAll('button').length, container.textContent);
		return () => c.$destroy();
	});
</script>

<div bind:this={source}><Child /></div>
<div bind:this={container}></div>

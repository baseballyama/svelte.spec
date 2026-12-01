<script>
	import { flushSync } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	function go() {
		const c = createClassComponent({ component: Child, target: container, sync: false });
		console.log('returned');
		flushSync();
		console.log('flushed');
		c.$destroy();
	}
</script>

<div bind:this={container}></div>
<button on:click={go}>go</button>

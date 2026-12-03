<script>
	import { mount, unmount } from 'svelte';
	import Component from './Component.svelte';
	let target;

	function generate() {
		for (let i = 0; i < 100; i++) {
			const props = $state({ text: 'hello' });
			const instance = mount(Component, { target, props });
			unmount(instance);
		}
	}
</script>

<button onclick={generate}>generate</button>
<div bind:this={target}></div>

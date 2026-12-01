<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';

	/** @type {HTMLElement} */
	let container;
	/** @type {any} */
	let app;
</script>

<button onclick={() => (app = mount(Child, { target: container, intro: false }))}>mount</button>
<button onclick={() => unmount(app)}>unmount</button>
<div bind:this={container}></div>

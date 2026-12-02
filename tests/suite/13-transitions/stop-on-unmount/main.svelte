<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';

	/** @type {HTMLElement} */
	let el;
	/** @type {any} */
	let instance;
</script>

<section bind:this={el}></section>
<button onclick={() => (instance = mount(Child, { target: el, intro: false }))}>mount</button>
<button onclick={() => unmount(instance)}>unmount</button>

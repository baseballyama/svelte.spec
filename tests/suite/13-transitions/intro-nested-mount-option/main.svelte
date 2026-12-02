<script>
	import { mount, unmount } from 'svelte';
	import Component from './Component.svelte';

	/** @type {HTMLElement} */
	let el;
	/** @type {any} */
	let instance;

	/** @param {boolean} [intro] */
	function go(intro) {
		if (instance) unmount(instance);
		instance = mount(Component, { target: el, intro });
	}
</script>

<section bind:this={el}></section>
<button onclick={() => go()}>default</button>
<button onclick={() => go(false)}>false</button>
<button onclick={() => go(true)}>true</button>

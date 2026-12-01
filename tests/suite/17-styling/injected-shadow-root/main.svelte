<script>
	import { mount, unmount } from 'svelte';
	import Item from './Item.svelte';

	/** @param {HTMLElement} node */
	function host(node) {
		const root = node.attachShadow({ mode: 'open' });
		const instance = mount(Item, { target: root });
		return () => unmount(instance);
	}
</script>

<div {@attach host}></div>

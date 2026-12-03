<script>
	import { setContext, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	setContext('k', 'main');

	/** @param {HTMLElement} node */
	function child(node) {
		const root = mount(Child, { target: node });
		return { destroy: () => unmount(root) };
	}
</script>

<div use:child></div>

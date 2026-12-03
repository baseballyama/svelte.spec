<script>
	import { mount, unmount } from 'svelte';
	import Item from './Item.svelte';

	/** @param {HTMLElement} node */
	function host(node) {
		const root = node.attachShadow({ mode: 'open' });
		const a = mount(Item, { target: root });
		const b = mount(Item, { target: root });
		return () => {
			unmount(a);
			unmount(b);
		};
	}
</script>

<Item />
<div class="one" {@attach host}></div>
<div class="two" {@attach host}></div>

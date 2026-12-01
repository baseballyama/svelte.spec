<script>
	import { mount, unmount } from 'svelte';
	import Item from './Item.svelte';

	export const doc = document.implementation.createHTMLDocument('other');

	$effect(() => {
		const instance = mount(Item, { target: doc.body });
		return () => unmount(instance);
	});
</script>

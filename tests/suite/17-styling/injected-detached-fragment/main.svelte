<script>
	import { mount, unmount } from 'svelte';
	import Item from './Item.svelte';

	export const doc = document.implementation.createHTMLDocument('other');
	export const fragment = doc.createDocumentFragment();

	$effect(() => {
		const instance = mount(Item, { target: fragment });
		return () => unmount(instance);
	});
</script>

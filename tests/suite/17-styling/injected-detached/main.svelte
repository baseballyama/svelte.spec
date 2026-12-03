<script>
	import { mount, unmount } from 'svelte';
	import Item from './Item.svelte';

	export const detached = document.createElement('div');
	export const doc = document.implementation.createHTMLDocument('other');
	export const foreign = doc.createElement('div');

	$effect(() => {
		const a = mount(Item, { target: detached });
		const b = mount(Item, { target: foreign });
		return () => {
			unmount(a);
			unmount(b);
		};
	});
</script>

<script>
	import { mount, unmount } from 'svelte';
	import Item from './Item.svelte';

	export const link = document.createElement('a');
	link.href = 'https://example.com/';

	$effect(() => {
		const item = mount(Item, { target: link });
		return () => {
			unmount(item);
		};
	});
</script>

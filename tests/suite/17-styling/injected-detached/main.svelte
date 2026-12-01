<script>
	import { mount, unmount } from 'svelte';
	import Item from './Item.svelte';

	export const detached = document.createElement('div');

	$effect(() => {
		const instance = mount(Item, { target: detached });
		return () => unmount(instance);
	});
</script>

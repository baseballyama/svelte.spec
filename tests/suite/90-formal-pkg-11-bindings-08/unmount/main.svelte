<script>
	import { mount, unmount } from 'svelte';
	import Page from './Page.svelte';

	let target;
	let page;
	export const start = () => (page = mount(Page, { target }));
	export const stop = () => unmount(page);
</script>

<div bind:this={target}></div>

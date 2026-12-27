<script>
	import { mount, unmount } from 'svelte';
	import App from './App.svelte';

	/** @type {HTMLElement} */
	let section;
	/** @type {any} */
	let app;

	export const start = () => {
		app = mount(App, { target: section, intro: true });
	};
	export const stop = () => unmount(app);
</script>

<section bind:this={section}></section>

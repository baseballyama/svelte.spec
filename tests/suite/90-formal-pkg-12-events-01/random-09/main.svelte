<script>
	import { mount, unmount } from 'svelte';
	import { on } from 'svelte/events';
	import App1 from './App1.svelte';
	import App2 from './App2.svelte';
	import App3 from './App3.svelte';

	const components = { App1: () => App1, App2: () => App2, App3: () => App3 };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
	export const listen = (node, type, fn, options) => on(node, type, fn, options);
</script>

<div data-n="e1">
	<article data-n="e2">
		<div data-n="e3">e3</div>
	</article>
	<article data-n="e4">
		<section data-n="e5">e5</section>
	</article>
</div>

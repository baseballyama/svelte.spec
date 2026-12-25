<script>
	import { mount, unmount } from 'svelte';
	import { on } from 'svelte/events';
	import App1 from './App1.svelte';
	import App2 from './App2.svelte';

	const components = { App1: () => App1, App2: () => App2 };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
	export const listen = (node, type, fn, options) => on(node, type, fn, options);
</script>

<section data-n="e1">
	<div data-n="e2" onclick={() => console.log('e2')}>
		<article data-n="e3">e3</article>
	</div>
	<section data-n="e4">
		<article data-n="e5">e5</article>
		<section data-n="e6" onclick={() => console.log('e6')}>e6</section>
	</section>
</section>

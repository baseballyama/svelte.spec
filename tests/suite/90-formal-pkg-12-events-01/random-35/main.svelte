<script>
	import { mount, unmount } from 'svelte';
	import { on } from 'svelte/events';
	import App1 from './App1.svelte';

	const components = { App1: () => App1 };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
	export const listen = (node, type, fn, options) => on(node, type, fn, options);
</script>

<section data-n="e1" onclick={() => console.log('e1')}>
	<section data-n="e2">
		<article data-n="e3" onclick={() => console.log('e3')}>e3</article>
		<div data-n="e4">e4</div>
	</section>
</section>

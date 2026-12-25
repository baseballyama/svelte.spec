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

<article data-n="e1" onclick={() => console.log('e1')}>
	<section data-n="e2">
		<section data-n="e3" onclick={() => console.log('e3')}>e3</section>
		<section data-n="e4">e4</section>
	</section>
	<div data-n="e5" onclick={() => console.log('e5')}>
		<article data-n="e6" onclick={() => console.log('e6')}>e6</article>
	</div>
</article>

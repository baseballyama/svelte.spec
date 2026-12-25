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

<section data-n="e1" onclick={() => console.log('e1')}>
	<div data-n="e2" onclick={() => console.log('e2')}>
		<div data-n="e3" onclick={() => console.log('e3')}>e3</div>
		<article data-n="e4">e4</article>
	</div>
	<div data-n="e5">
		<article data-n="e6" onclick={() => console.log('e6')}>e6</article>
		<article data-n="e7" onclick={() => console.log('e7')}>e7</article>
	</div>
</section>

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
	<article data-n="e2">
		<article data-n="e3" onclick={(e) => { console.log('e3'); e.stopImmediatePropagation(); }}>e3</article>
		<section data-n="e4" onclick={() => console.log('e4')}>e4</section>
	</article>
	<article data-n="e5">
		<section data-n="e6" onclick={() => console.log('e6')}>e6</section>
	</article>
</section>

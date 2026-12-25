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
	<article data-n="e2" onclick={() => console.log('e2')}>
		<div data-n="e3" onclick={() => console.log('e3')}>e3</div>
		<div data-n="e4" onclick={() => console.log('e4')}>e4</div>
	</article>
	<article data-n="e5" onclick={() => console.log('e5')}>
		<div data-n="e6">e6</div>
		<article data-n="e7" onclick={() => console.log('e7')}>e7</article>
	</article>
</article>

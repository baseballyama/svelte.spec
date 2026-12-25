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

<section data-n="e1" onclick={() => console.log('e1')}>
	<section data-n="e2" onclick={() => console.log('e2')}>
		<section data-n="e3" onclick={() => console.log('e3')}>e3</section>
		<section data-n="e4" onclick={() => console.log('e4')}>e4</section>
	</section>
</section>

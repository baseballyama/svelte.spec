<script>
	import { mount, unmount } from 'svelte';
	import { on } from 'svelte/events';

	const components = { Late: async () => (await import('./Late.svelte')).default };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
	export const listen = (node, type, fn, options) => on(node, type, fn, options);
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={() => console.log('b')}>b</div>
</div>

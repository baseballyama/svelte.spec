<script>
	import { mount, unmount } from 'svelte';

	const components = { Late: async () => (await import('./Late.svelte')).default };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={() => console.log('b')}>b</div>
</div>

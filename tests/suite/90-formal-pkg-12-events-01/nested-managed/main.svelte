<script>
	import { mount, unmount } from 'svelte';
	import { on } from 'svelte/events';
	import Inner from './Inner.svelte';

	const components = { Inner: () => Inner };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
	export const listen = (node, type, fn, options) => on(node, type, fn, options);
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={() => console.log('b')}>
		<div data-n="c" onclick={() => console.log('c')}>c</div>
	</div>
</div>

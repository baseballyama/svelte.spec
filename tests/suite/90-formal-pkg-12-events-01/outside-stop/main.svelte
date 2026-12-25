<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';

	const components = { Inner: () => Inner };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={(e) => { console.log('b'); e.stopPropagation(); }}>b</div>
	<div data-n="c" onclick={() => console.log('c')}>c</div>
</div>

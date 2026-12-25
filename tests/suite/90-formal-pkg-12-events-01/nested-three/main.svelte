<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	import Inner2 from './Inner2.svelte';

	const components = { Inner: () => Inner, Inner2: () => Inner2 };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={() => console.log('b')}>b</div>
</div>

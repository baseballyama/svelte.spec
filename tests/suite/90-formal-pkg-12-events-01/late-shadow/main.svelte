<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';

	const components = { Inner: () => Inner, Late: async () => (await import('./Late.svelte')).default };
	export async function mountInto(name, target, anchor) {
		const app = mount(await components[name](), { target, anchor });
		return { app, off: () => unmount(app) };
	}

	let Shown = $state.raw(null);
	export async function show(name) {
		Shown = await components[name]();
	}
</script>

<div data-n="a">
	<div data-n="b" onclick={() => console.log('b')}>b</div>
</div>
{#if Shown}
	<Shown />
{/if}

<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';

	const L = (globalThis.__log = []);
	const h = (globalThis.__h = (id, stop) => (e) => {
		L.push(id);
		if (stop) e.stopPropagation();
	});
	const inner = (el) => {
		const app = mount(Inner, { target: el });
		return () => unmount(app);
	};
</script>

<svelte:body onclick={h(4, 0)} />
<svelte:document onclick={h(5, 0)} />
<svelte:window onclick={h(6, 1)} />
<div onclick={h(3, 0)} {@attach inner}></div>

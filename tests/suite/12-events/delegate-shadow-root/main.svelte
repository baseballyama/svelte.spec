<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	let host;
	$effect(() => {
		const root = host.attachShadow({ mode: 'open' });
		const app = mount(Inner, { target: root });
		return () => unmount(app);
	});
</script>

<div onclick={() => console.log('host div')}>
	<div bind:this={host}></div>
</div>

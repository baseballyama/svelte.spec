<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	let container;
	$effect(() => {
		const app = mount(Inner, { target: container });
		return () => unmount(app);
	});
</script>

<div onclick={() => console.log('outer')}>
	<div bind:this={container} onclick={() => console.log('container')}></div>
</div>

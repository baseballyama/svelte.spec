<script>
	import { mount, unmount, onMount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	onMount(() => {
		const c = mount(Child, { target: container, events: { ping: (e) => console.log('ping', e.detail) } });
		return () => unmount(c);
	});
</script>

<div bind:this={container}></div>

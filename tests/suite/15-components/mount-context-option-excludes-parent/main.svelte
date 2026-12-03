<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import Child from './Child.svelte';
	setContext('k', 'main');
	let host;

	onMount(() => {
		const root = mount(Child, { target: host, context: new Map([['given', 'option']]) });
		return () => unmount(root);
	});
</script>

<div bind:this={host}></div>

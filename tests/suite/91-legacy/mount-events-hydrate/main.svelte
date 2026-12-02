<script>
	import { hydrate, unmount, onMount } from 'svelte';
	import Child from './Child.svelte';
	let source;
	let container;
	onMount(() => {
		container.innerHTML = source.innerHTML;
		const c = hydrate(Child, { target: container, events: { ping: (e) => console.log('ping', e.detail) } });
		return () => unmount(c);
	});
</script>

<div bind:this={source}><Child /></div>
<div bind:this={container}></div>

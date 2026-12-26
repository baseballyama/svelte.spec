<script>
	import { mount, onMount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	onMount(() => {
		const instance = mount(Child, { target: container, events: { ping: () => console.log('option') } });
		instance.$on('pong', () => {});
		instance.$on('ping', () => console.log('$on'));
		container.querySelector('button').click();
	});
</script>

<div bind:this={container}></div>

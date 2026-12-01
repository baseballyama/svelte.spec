<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let el;
	$effect(() => {
		mount(Child, { target: el, transformError: async (error) => ({ message: 'async ' + error.message }) });
	});
</script>

<div bind:this={el}></div>

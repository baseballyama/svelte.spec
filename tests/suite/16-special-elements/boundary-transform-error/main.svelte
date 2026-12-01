<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let el;
	$effect(() => {
		mount(Child, { target: el, transformError: (error) => ({ message: 'transformed ' + error.message }) });
	});
</script>

<div bind:this={el}></div>

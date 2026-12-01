<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let el;
	$effect(() => {
		mount(Child, {
			target: el,
			transformError: (error) => {
				if (error.message === 'x') throw new Error('thrown by transformError');
				return error;
			}
		});
	});
</script>

<div bind:this={el}></div>

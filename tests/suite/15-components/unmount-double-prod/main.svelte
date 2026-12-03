<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let host;

	function go() {
		const instance = mount(Child, { target: host });
		unmount(instance);
		const second = unmount(instance);
		console.log(second instanceof Promise);
		// registered first, so it runs first only if the promise is already resolved
		second.then(() => console.log('resolved'));
		Promise.resolve().then(() => console.log('microtask'));
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}></div>

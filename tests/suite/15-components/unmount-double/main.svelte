<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let host;

	function go() {
		const instance = mount(Child, { target: host });
		unmount(instance);
		const second = unmount(instance);
		console.log(second instanceof Promise);
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}></div>

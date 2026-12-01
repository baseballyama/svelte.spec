<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let host;

	function go() {
		const instance = mount(Child, { target: host });
		const promise = unmount(instance, { outro: true });
		console.log(`removed ${host.innerHTML === ''}`);
		promise.then(() => console.log('resolved'));
		Promise.resolve().then(() => console.log('microtask'));
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}></div>

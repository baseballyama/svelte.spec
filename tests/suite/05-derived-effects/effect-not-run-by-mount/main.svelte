<script>
	import { mount, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let el;
	function go() {
		const c = mount(Child, { target: el });
		console.log('mounted');
		flushSync();
		console.log('flushed');
		unmount(c);
	}
</script>

<button onclick={go}>go</button>
<div bind:this={el}></div>

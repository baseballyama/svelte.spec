<script>
	import { mount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let host;

	function go() {
		mount(Child, { target: host });
		console.log('after mount');
		flushSync();
		console.log('after flushSync');
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}></div>

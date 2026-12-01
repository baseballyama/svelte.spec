<script>
	import { mount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let el;
	function go() {
		mount(Child, { target: el });
		console.log('mount returned, failed rendered: ' + (el.querySelector('b') !== null));
		flushSync();
		console.log('flushSync returned, failed rendered: ' + (el.querySelector('b') !== null));
	}
</script>

<div bind:this={el}></div>
<button onclick={go}>go</button>

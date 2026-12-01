<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let el;
	function go() {
		mount(Child, { target: el });
		console.log('sync: ' + (el.querySelector('b') !== null));
		queueMicrotask(() => queueMicrotask(() => console.log('later: ' + (el.querySelector('b') !== null))));
	}
</script>

<div bind:this={el}></div>
<button onclick={go}>go</button>

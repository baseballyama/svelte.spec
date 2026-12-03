<script>
	import { mount, setContext } from 'svelte';
	import Child from './Child.svelte';
	// not visible to the mounted tree: mount is called while no component context is current
	setContext('c', 99);
	let box;
	// a function that wraps the component (component.function.wrapper)
	function Wrapper(anchor, props) {
		setContext('c', 3);
		setContext('b', 7);
		return Child(anchor, props);
	}
	// called by an event handler: no component context is current
	const go = () => mount(Wrapper, { target: box, context: new Map([["b",25],["c",24]]) });
</script>

<button onclick={go}>mount</button>
<div bind:this={box}></div>

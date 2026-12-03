<script>
	import { mount } from 'svelte';
	import Broken from './Broken.svelte';
	let container;
	function go() {
		try {
			mount(Broken, { target: container });
			console.log('mounted');
		} catch (e) {
			console.log('caught ' + e.message);
		}
	}
</script>

<div bind:this={container}></div>
<button onclick={go}>mount</button>

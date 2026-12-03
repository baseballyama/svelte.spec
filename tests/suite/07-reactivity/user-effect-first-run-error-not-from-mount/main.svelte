<script>
	import { mount, flushSync } from 'svelte';
	import Broken from './Broken.svelte';
	let container;
	let n = $state(0);
	function go() {
		n++;
		try {
			mount(Broken, { target: container });
			console.log('mounted');
		} catch (e) {
			console.log('mount threw ' + e.message);
		}
		try {
			flushSync();
			console.log('flushed');
		} catch (e) {
			console.log('flush threw ' + e.message);
		}
	}
</script>

<div bind:this={container}></div>
<output>{n}</output>
<button onclick={go}>mount</button>
<button onclick={() => n++}>inc</button>

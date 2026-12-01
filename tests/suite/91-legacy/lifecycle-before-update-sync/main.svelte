<script>
	import { mount, unmount, flushSync } from 'svelte';
	import L from './L.svelte';
	function go() {
		const div = document.createElement('div');
		const instance = mount(L, { target: div });
		console.log('mount returned');
		flushSync();
		console.log('flushed');
		unmount(instance);
	}
</script>

<button on:click={go}>go</button>

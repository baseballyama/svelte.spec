<script>
	import { mount, unmount, setContext } from 'svelte';
	import Greeting from './Greeting.svelte';

	let host;
	let other;

	function Wrapper(...args) {
		setContext('greeting', 'hi');
		return Greeting(...args);
	}

	function go() {
		mount(Wrapper, { target: host, props: { name: 'A' } });
		mount(Greeting, { target: other, props: { name: 'B' } });
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}></div>
<div bind:this={other}></div>

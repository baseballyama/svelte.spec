<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let host;

	function go() {
		mount(Child, { target: host });
		mount(Child, { target: host, props: { text: 'second' } });
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}><span>existing</span></div>

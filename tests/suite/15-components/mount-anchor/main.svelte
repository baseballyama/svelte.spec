<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let host;
	let anchor;

	function go() {
		mount(Child, { target: host, anchor, props: { text: 'mounted' } });
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}><span>a</span><span bind:this={anchor}>b</span></div>

<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let { intro } = $props();
	let host;
</script>

<button onclick={() => mount(Child, intro === undefined ? { target: host } : { target: host, intro })}>go</button>
<div bind:this={host}></div>

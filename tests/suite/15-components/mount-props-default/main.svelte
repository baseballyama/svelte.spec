<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let host;
</script>

<button onclick={() => mount(Child, { target: host })}>go</button>
<div bind:this={host}></div>

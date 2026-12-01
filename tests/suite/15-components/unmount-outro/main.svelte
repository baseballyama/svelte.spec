<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let host;
	let instance;
</script>

<button onclick={() => (instance = mount(Child, { target: host, intro: false }))}>mount</button>
<button onclick={() => unmount(instance, { outro: true }).then(() => console.log('resolved'))}>unmount</button>
<div bind:this={host}></div>

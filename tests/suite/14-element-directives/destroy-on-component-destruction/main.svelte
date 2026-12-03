<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let show = $state(true);
	let host;
	let instance;
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => (instance = mount(Child, { target: host, props: { label: 'root' } }))}>mount</button>
<button onclick={() => unmount(instance)}>unmount</button>
{#if show}<Child label="child" />{/if}
<div bind:this={host}></div>

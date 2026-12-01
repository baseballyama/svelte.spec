<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';

	let object = $state({ count: 0 });
	let host;
</script>

<div bind:this={host}></div>
<button onclick={() => mount(Child, { target: host, props: { object } })}>mount</button>

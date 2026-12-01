<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let host;
	const props = $state({ text: 'one' });
</script>

<button onclick={() => mount(Child, { target: host, props })}>go</button>
<button onclick={() => (props.text = 'two')}>change</button>
<div bind:this={host}></div>

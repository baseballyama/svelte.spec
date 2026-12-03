<script>
	import { mount, onMount } from 'svelte';
	import Child from './Child.svelte';
	let host;
	const props = $state({ foo: 'foo' });
	onMount(() => {
		mount(Child, { target: host, props });
	});
</script>

<button onclick={() => { props.bar = 'bar'; props.foo = 'FOO'; }}>add</button>
<button onclick={() => delete props.bar}>remove</button>
<div bind:this={host}></div>

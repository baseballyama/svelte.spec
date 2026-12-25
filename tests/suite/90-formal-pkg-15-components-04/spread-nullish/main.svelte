<script>
	import Child from './Child.svelte';
	let s = $state(null);
	let w = $state.raw(undefined);
	const steps = [
		() => { s = {"b":1}; },
		() => { w = {"a":2}; },
		() => { s = undefined; w = null; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child a="1" {...null} {...undefined} {...s} {...w} />

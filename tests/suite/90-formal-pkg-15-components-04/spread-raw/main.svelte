<script>
	import Child from './Child.svelte';
	let r = $state.raw({"a":1});
	const steps = [
		() => { r = {"b":2}; },
		() => { r.a = 3; },
		() => { r = {"a":4}; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child {...r} />

<script>
	import Child from './Child.svelte';
	let s = $state({"a":1,"b":{"x":1}});
	const steps = [
		() => { s.a = 2; },
		() => { s.c = 3; },
		() => { delete s.a; },
		() => { s.b = null; },
		() => { s = {"c":4,"a":5}; },
		() => { s.a = undefined; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child {...s} />

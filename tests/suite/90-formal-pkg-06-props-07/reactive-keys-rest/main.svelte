<script>
	import Child from './Child.svelte';
	let s = $state({"b":1});
	const steps = [
		() => { s.c = 3; },
		() => { delete s.b; },
		() => { s.a = 1; },
		() => { delete s.c; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child x="1" {...s} />

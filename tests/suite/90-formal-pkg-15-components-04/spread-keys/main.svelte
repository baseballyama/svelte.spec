<script>
	import Child from './Child.svelte';
	let s = $state({"b":1,"a":1});
	const steps = [
		() => { s.c = 3; },
		() => { s.c = 4; },
		() => { delete s.b; },
		() => { delete s.c; },
		() => { s.y = 5; },
		() => { s.b = undefined; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child x="1" {...s} y="2" />

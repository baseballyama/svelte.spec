<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let r = $state.raw(1);
	let s = $state({"b":1});
	const steps = [
		() => { n = 2; },
		() => { r = 2; },
		() => { s.b = 2; },
		() => { s.c = 3; },
		() => { s.o = "spread"; },
		() => { delete s.o; delete s.c; },
		() => { s = {"c":4}; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child n={n} r={r} t="{n}-{r}" o="attribute" {...s} />

<script>
	import Child from './Child.svelte';
	let s = $state({});
	let t = $state({"b":"t"});
	const steps = [
		() => { s.a = "s"; },
		() => { s.b = "s"; s.c = "s"; },
		() => { delete t.b; },
		() => { t.a = "t"; },
		() => { delete s.a; delete t.a; },
		() => { s = null; t = undefined; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child a="1" {...s} b="2" {...t} c="3" />

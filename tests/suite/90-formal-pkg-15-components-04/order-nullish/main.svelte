<script>
	import Child from './Child.svelte';
	const x = {"a":null};
	let s = $state({"a":1,"b":1});
	const steps = [
		() => { s.b = 2; s.a = undefined; },
		() => { s.c = 3; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child a="1" {...s} {...x} b={undefined} />

<script>
	import Child from './Child.svelte';
	let n = $state("red");
	const o = {"a":2};
	const steps = [
		() => { n = "green"; },
		() => { n = undefined; },
		() => { n = 5; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child --x="blue" a="1" --y={n} --z={null} --W="{n}-{null}1" -b="3" {...o} --e="" />

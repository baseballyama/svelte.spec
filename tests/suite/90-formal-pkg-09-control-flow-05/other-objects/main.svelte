<script>
	let c = $state.raw({});
	const steps = [
		() => { c = ["a"]; },
		() => { c = { 0: "a", 1: "b" }; },
		() => { c = "b"; },
		() => { c = { size: 2 }; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

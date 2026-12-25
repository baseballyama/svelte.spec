<script>
	let c = $state.raw({ 0: "a", 2: "c", length: 3 });
	const steps = [
		() => { c = { 0: "a", length: 0 }; },
		() => { c = { 0: "b", 1: "ignored", length: 1 }; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

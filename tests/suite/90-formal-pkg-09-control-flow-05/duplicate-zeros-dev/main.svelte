<script>
	let c = $state.raw([0, 1]);
	const steps = [
		() => { c = [-0, 1]; },
		() => { c = [1, 0, -0]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x)}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

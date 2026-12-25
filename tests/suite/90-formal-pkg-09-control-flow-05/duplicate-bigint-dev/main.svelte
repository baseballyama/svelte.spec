<script>
	let c = $state.raw([1n, 1, "1", true]);
	const steps = [
		() => { c = [1n, 2, 1n]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x)}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

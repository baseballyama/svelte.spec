<script>
	let c = $state.raw([NaN, 1]);
	const steps = [
		() => { c = [1, NaN]; },
		() => { c = [NaN, 1, NaN]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x)}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

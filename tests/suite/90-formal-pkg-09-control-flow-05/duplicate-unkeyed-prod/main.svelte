<script>
	let c = $state.raw(["a", "a"]);
	const steps = [
		() => { c = ["a", "a", "a"]; },
		() => { c = [NaN, NaN]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw(["a", "b", "a"]);
	const steps = [
	];
	let step = 0;
</script>

<output>{#each c as x, i (x)}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

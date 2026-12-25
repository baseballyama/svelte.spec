<script>
	let c = $state.raw(undefined);
	const steps = [
		() => { c = ["a"]; },
		() => { c = undefined; },
		() => { c = null; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

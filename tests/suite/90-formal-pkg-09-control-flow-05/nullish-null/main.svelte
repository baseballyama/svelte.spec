<script>
	let c = $state.raw(null);
	const steps = [
		() => { c = ["a"]; },
		() => { c = null; },
		() => { c = ["b", "c"]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

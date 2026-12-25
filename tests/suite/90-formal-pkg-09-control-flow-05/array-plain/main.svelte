<script>
	let c = $state.raw(["a", "b"]);
	const steps = [
		() => { c = ["b", undefined, null, "c"]; },
		() => { c = []; },
		() => { c = [0, -0, NaN, 1.5, -2]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw(["a", "b", "c"]);
	const steps = [
		() => { c = ["c", "a"]; },
		() => { c = ["a", "d", "a"]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x)}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

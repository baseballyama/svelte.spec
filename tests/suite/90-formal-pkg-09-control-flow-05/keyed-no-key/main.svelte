<script>
	let c = $state.raw(["a", "b", "c"]);
	const steps = [
		() => { c = ["c", "a", "b"]; },
		() => { c = ["b", "b"]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw(["a", "b"]);
	const steps = [
		() => { c = ["b", "a"]; },
		() => { c = ["a", "a"]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (i + ':' + x)}<p>{x}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw([]);
	const steps = [
		() => { c = ["a", "b"]; },
	];
	let step = 0;
</script>

<output>{#each c as x (({ id: x }))}<p>{x}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

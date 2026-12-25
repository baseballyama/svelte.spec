<script>
	let c = $state.raw([]);
	const steps = [
		() => { c = ["a"]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i ([i])}<p>{x}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

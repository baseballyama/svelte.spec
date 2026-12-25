<script>
	let c = $state.raw([]);
	const steps = [
		() => { c = [{ k: 1, t: "x" }, { k: 1, t: "y" }]; },
	];
	let step = 0;
</script>

<output>{#each c as x (x.k)}<p>{x.t}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

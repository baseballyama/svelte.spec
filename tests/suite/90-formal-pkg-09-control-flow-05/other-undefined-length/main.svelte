<script>
	let c = $state.raw(["a"]);
	const steps = [
		() => { c = { 0: "a", length: undefined }; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

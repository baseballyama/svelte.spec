<script>
	let c = $state.raw([[1, 2], [], [[3]]]);
	const steps = [
		() => { c = [new Set([1]), new Map([[1, 2]]), { length: 2 }]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

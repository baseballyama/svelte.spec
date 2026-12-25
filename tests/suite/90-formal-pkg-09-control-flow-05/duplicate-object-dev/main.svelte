<script>
	const o = { k: 1 };
	const o2 = { k: 1 };
	let c = $state.raw([o, o2]);
	const steps = [
		() => { c = [o2, o]; },
		() => { c = [o, "x", o]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x)}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

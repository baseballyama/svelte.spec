<script>
	let c = $state.raw(3);
	const steps = [
		() => { c = ["a"]; },
		() => { c = NaN; },
		() => { c = ["b"]; },
		() => { c = Infinity; },
		() => { c = 0; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

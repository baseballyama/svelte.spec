<script>
	let c = $state.raw(new Set(["b", "a", "b"]));
	const steps = [
		() => { c = new Set([]); },
		() => { c = new Set([NaN, 0, -0, NaN, "0"]); },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

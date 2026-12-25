<script>
	let c = $state.raw(new Set(["a", "b"]));
	const steps = [
		() => { c = undefined; },
		() => { c = (function* () { yield "c"; })(); },
		() => { c = null; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

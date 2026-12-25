<script>
	let c = $state.raw(new Set(["a", "b"]));
	const steps = [
		() => { c = (function* () { yield "b"; yield "a"; yield "b"; })(); },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x)}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

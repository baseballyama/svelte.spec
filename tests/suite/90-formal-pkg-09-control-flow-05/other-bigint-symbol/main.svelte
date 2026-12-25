<script>
	let c = $state.raw(["a"]);
	const steps = [
		() => { c = 3n; },
		() => { c = new Set(["a"]); },
		() => { c = Symbol(); },
		() => { c = ["b"]; },
		() => { c = 0n; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw(["z"]);
	const steps = [
		() => { c = { 0: "a", length: 1.5 }; },
		() => { c = { 1: "b", length: "2" }; },
		() => { c = { 0: "a", length: -1 }; },
		() => { c = { 0: "a", length: NaN }; },
		() => { c = { 0: "d", length: true }; },
		() => { c = { 0: "a", length: null }; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

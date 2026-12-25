<script>
	function proxied(value) {
		const state = $state(value);
		return state;
	}
	let c = $state.raw(proxied(["a", "b", "c"]));
	const steps = [
		() => { c = proxied([]); },
		() => { c = proxied([undefined, "x"]); },
		() => { c = ["x"]; },
		() => { c = proxied(["y", "x"]); },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

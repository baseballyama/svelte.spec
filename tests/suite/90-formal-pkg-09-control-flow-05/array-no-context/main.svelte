<script>
	function proxied(value) {
		const state = $state(value);
		return state;
	}
	let c = $state.raw(["a", "b"]);
	const steps = [
		() => { c = ["a"]; },
		() => { c = proxied(["a", "b", "c"]); },
		() => { c = []; },
	];
	let step = 0;
</script>

<output>{#each c, i}<p>item {i}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

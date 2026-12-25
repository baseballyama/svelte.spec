<script>
	let c = $state.raw([{ k: undefined, t: "u" }, { k: null, t: "n" }]);
	const steps = [
		() => { c = [{ k: undefined, t: "u" }, { t: "m" }]; },
	];
	let step = 0;
</script>

<output>{#each c as x (x.k)}<p>{x.t}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

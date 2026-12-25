<script>
	let c = $state.raw([{ k: 7, t: "a" }, { k: 8, t: "b" }]);
	const steps = [
		() => { c = [{ k: 8, t: "b" }, { k: 7, t: "a" }]; },
		() => { c = [{ k: null, t: "c" }, { k: 0, t: "d" }]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x.k ?? i)}<p>{x.t}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

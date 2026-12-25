<script>
	let c = $state.raw([{ k: 1, t: "a" }, { k: 2, t: "b" }, { k: "1", t: "c" }]);
	const steps = [
		() => { c = [{ k: "1", t: "c2" }, { k: 3, t: "d" }, { k: 1, t: "a2" }]; },
		() => { c = [{ k: 2, t: "b" }]; },
		() => { c = []; },
	];
	let step = 0;
</script>

<output>{#each c as x (x.k)}<p>{x.t}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let calls = 0;
	const tick = () => calls++;
	let c = $state.raw([{ k: 1, t: "a" }, { k: 2, t: "b" }]);
	const steps = [
		() => { c = [{ k: 2, t: "b" }, { k: 1, t: "a" }]; },
		() => { c = [{ k: 1, t: "a" }, { f: true, k: 3, t: "c" }, { k: 2, t: "b" }]; },
	];
	let step = 0;
</script>

<output>{#each c as x (x.f ? tick() : x.k)}<p>{x.t}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

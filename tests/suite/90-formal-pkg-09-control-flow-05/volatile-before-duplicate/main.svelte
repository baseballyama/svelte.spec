<script>
	let calls = 0;
	const tick = () => calls++;
	let c = $state.raw([{ k: 1, t: "a" }, { k: 1, t: "b" }, { f: true, k: 2, t: "c" }]);
	const steps = [
	];
	let step = 0;
</script>

<output>{#each c as x (x.f ? tick() : x.k)}<p>{x.t}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

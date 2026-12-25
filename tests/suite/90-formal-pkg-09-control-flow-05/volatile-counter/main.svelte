<script>
	let calls = 0;
	const tick = () => calls++;
	let c = $state.raw(["a", "b"]);
	const steps = [
	];
	let step = 0;
</script>

<output>{#each c as x (tick())}<p>{x}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

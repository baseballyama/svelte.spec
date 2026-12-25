<script>
	let c = $state.raw(["a"]);
	const steps = [
	];
	let step = 0;
</script>

<output>{#each c as x ([x])}<p>{x}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw(new Map([["k", 1], ["j", 2]]));
	const steps = [
		() => { c = new Map([["j", 1], ["k", 2], ["j", 3]]); },
		() => { c = new Map([]); },
	];
	let step = 0;
</script>

<output>{#each c as [k, v], i}<p>{i}:{k}={v}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw(["a", "b", "c"]);
	const steps = [
		() => { c = ["c", "a", "b"]; },
		() => { c = ["b", "d"]; },
	];
	let step = 0;
</script>

<output>{#each c as i, j (i)}<p>{j}:{i}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw({ a: 1, *[Symbol.iterator]() { yield "x"; yield "y"; } });
	const steps = [
		() => { c = { *[Symbol.iterator]() {  } }; },
		() => { c = { *[Symbol.iterator]() { yield "y"; } }; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

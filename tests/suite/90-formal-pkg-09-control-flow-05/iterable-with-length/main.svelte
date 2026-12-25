<script>
	let c = $state.raw(["z"]);
	const steps = [
		() => { c = { 0: "indexed", length: 1, *[Symbol.iterator]() { yield "x"; yield "y"; } }; },
		() => { c = { length: 3, *[Symbol.iterator]() {  } }; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

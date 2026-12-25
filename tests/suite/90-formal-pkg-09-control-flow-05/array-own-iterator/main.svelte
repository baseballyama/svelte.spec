<script>
	let c = $state.raw(Object.assign(["a", "b"], { *[Symbol.iterator]() { yield "z"; } }));
	const steps = [
		() => { c = ["c"]; },
		() => { c = Object.assign(["d", "e"], { *[Symbol.iterator]() {  } }); },
		() => { c = Object.assign(["f"], { [Symbol.iterator]: undefined }); },
		() => { c = Object.assign([], { *[Symbol.iterator]() { yield "y"; yield "z"; } }); },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let c = $state.raw((function* () { yield "a"; yield "b"; yield "a"; })());
	const steps = [
		() => { c = (function* () {  })(); },
		() => { c = (function* () { yield undefined; yield "z"; })(); },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{String(x)}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>

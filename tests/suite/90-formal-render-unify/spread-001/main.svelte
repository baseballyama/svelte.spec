<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "$$x": undefined, "on": null });
	const steps = [
		() => { obj = { "data-c": "x", "on": null, "ONCLICK": "x" }; },
		() => { obj = { "data-a": 0, "data-c": f1, "$$x": "", "onclick": f1, "on": f2, "ONCLICK": f1 }; },
		() => { obj = { "data-a": "", "data-c": undefined, "ONCLICK": "x" }; },
		() => { obj = { "data-a": f2, "data-b": true, "on": null, "ONCLICK": "x" }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

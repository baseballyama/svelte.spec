<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-b": 0, "$$x": "" });
	const steps = [
		() => { obj = { "data-a": null, "data-b": "", "data-c": undefined, "$$x": f1, "onclick": f1, "on": f1 }; },
		() => { obj = { "data-b": 0, "data-c": "x", "onclick": null, "ONCLICK": f1 }; },
		() => { obj = { "data-a": 0, "data-c": "x", "$$x": undefined, "on": null, "ONCLICK": f1 }; },
		() => { obj = { "data-c": false, "$$x": f2, "on": f1 }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-b": "", "onclick": null, "ONCLICK": null });
	const steps = [
		() => { obj = { "data-a": f1, "data-c": undefined, "onclick": f1, "on": null, "ONCLICK": "x" }; },
		() => { obj = { "data-b": 7, "data-c": f1, "$$x": f2, "onclick": f1, "on": f1 }; },
		() => { obj = { "data-a": 7, "data-b": null, "data-c": 7, "$$x": undefined, "onclick": f1, "on": null, "ONCLICK": null }; },
		() => { obj = { "data-a": false, "$$x": f2, "onclick": f1, "on": f2, "ONCLICK": "x" }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

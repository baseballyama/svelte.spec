<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-a": null, "data-b": true, "$$x": "", "ONCLICK": null });
	const steps = [
		() => { obj = { "data-a": f1, "data-c": true, "$$x": null, "on": f1 }; },
		() => { obj = { "data-a": "x", "data-b": "", "onclick": null, "ONCLICK": null }; },
		() => { obj = { "data-b": f1, "data-c": 0, "$$x": 7, "onclick": f2, "on": f2, "ONCLICK": f1 }; },
		() => { obj = { "data-a": 0, "ONCLICK": f1 }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

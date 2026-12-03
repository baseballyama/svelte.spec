<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-c": null, "$$x": undefined, "ONCLICK": null });
	const steps = [
		() => { obj = { "data-c": "x", "on": null }; },
		() => { obj = { "data-a": true, "data-c": 7, "$$x": false, "onclick": f2, "on": f2, "ONCLICK": f1 }; },
		() => { obj = { "data-a": f1, "data-b": undefined, "data-c": undefined, "ONCLICK": null }; },
		() => { obj = { "data-a": undefined, "data-b": "", "onclick": f1, "on": f1 }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

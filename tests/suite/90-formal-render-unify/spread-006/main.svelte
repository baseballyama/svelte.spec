<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-a": 0, "data-b": 0, "data-c": f1, "on": null, "ONCLICK": f1 });
	const steps = [
		() => { obj = { "data-a": undefined, "data-b": true, "data-c": f1, "$$x": 0, "on": null }; },
		() => { obj = { "data-a": true, "data-c": "x", "$$x": true, "onclick": f1 }; },
		() => { obj = { "data-a": undefined, "data-b": null, "$$x": 0, "onclick": f1, "ONCLICK": null }; },
		() => { obj = { "data-c": true, "$$x": true, "on": null }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

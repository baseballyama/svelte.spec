<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-a": 7, "data-c": "x", "$$x": 0 });
	const steps = [
		() => { obj = { "data-a": 7, "data-b": 7, "data-c": "", "onclick": f1, "on": null }; },
		() => { obj = { "data-b": undefined, "$$x": f1, "onclick": null }; },
		() => { obj = { "data-a": undefined, "data-b": true, "data-c": false, "$$x": true, "ONCLICK": "x" }; },
		() => { obj = { "data-a": f1, "data-b": f1, "$$x": "", "onclick": f2 }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

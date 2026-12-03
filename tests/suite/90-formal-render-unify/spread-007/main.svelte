<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-b": 0, "data-c": undefined, "onclick": f1 });
	const steps = [
		() => { obj = { "data-a": undefined, "data-c": 0, "on": f1, "ONCLICK": "x" }; },
		() => { obj = { "data-a": "x", "data-b": true, "onclick": f2, "on": f1, "ONCLICK": f1 }; },
		() => { obj = { "data-b": false, "data-c": true, "$$x": f2, "onclick": f1, "ONCLICK": f1 }; },
		() => { obj = { "data-c": f2, "on": f1, "ONCLICK": f1 }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

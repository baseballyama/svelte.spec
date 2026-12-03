<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-a": 7, "data-b": f2, "$$x": 0, "onclick": f2, "on": f2, "ONCLICK": f1 });
	const steps = [
		() => { obj = { "data-b": true, "data-c": "" }; },
		() => { obj = { "data-b": "", "data-c": true, "$$x": null, "onclick": f2, "on": f1, "ONCLICK": null }; },
		() => { obj = { "data-b": "x", "onclick": null, "on": f1, "ONCLICK": f1 }; },
		() => { obj = { "data-a": false, "data-b": undefined, "data-c": false, "on": f1 }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

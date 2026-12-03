<script>
	const f1 = () => {};
	const f2 = () => {};
	let obj = $state.raw({ "data-a": 0, "data-b": undefined, "data-c": 7, "ONCLICK": f1 });
	const steps = [
		() => { obj = { "data-b": 7, "$$x": 0, "onclick": null, "ONCLICK": f1 }; },
		() => { obj = { "data-a": 7, "data-b": f2, "$$x": null, "onclick": f2 }; },
		() => { obj = { "data-a": f1, "data-b": null }; },
		() => { obj = { "data-b": true, "data-c": "", "$$x": false }; },
	];
	let step = 0;
</script>

<output><div data-a="s0" {...obj}></div></output>
<button onclick={() => steps[step++]()}>next</button>

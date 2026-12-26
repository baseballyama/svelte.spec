<script>
	let a = $state({ x: 1 });
	let n = $state(0);
	const first = a;
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { n = 1; },
		() => { a = { x: 1 }; },
		() => { n = 2; },
		() => { a = first; },
		() => { n = 6; },
		() => { n = 7; },
	];
	let step = 0;
</script>

<output>{#key check('k', ((n > 5) || a))}<b>{a.x}</b><u>{n}</u>{/key}</output>
<button onclick={() => steps[step++]()}>next</button>

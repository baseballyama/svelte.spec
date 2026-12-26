<script>
	let a = $state(0);
	let b = $state(1);
	let x = $state(10);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { b = 0; },
		() => { b = -0; x = 11; },
		() => { a = NaN; b = NaN; },
		() => { a = 0; },
		() => { a = false; x = 12; },
		() => { a = ''; b = 0; },
		() => { b = '0'; },
		() => { a = '0'; },
		() => { b = null; a = null; },
		() => { a = undefined; b = undefined; },
	];
	let step = 0;
</script>

<output>{#key check('k', (a || b))}<b>{x}</b><u>{(b > 0)}</u>{/key}</output>
<button onclick={() => steps[step++]()}>next</button>

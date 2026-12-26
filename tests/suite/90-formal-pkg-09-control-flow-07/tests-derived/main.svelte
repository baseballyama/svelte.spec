<script>
	let a = $state(1);
	let b = $state(0);
	let d = $derived((a > 2));
	let s = $derived((a + b));
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { a = 0; },
		() => { a = 1; b = 1; },
		() => { a = 3; },
		() => { a = 4; },
		() => { a = 2; b = 0; },
		() => { b = -5; },
	];
	let step = 0;
</script>

<output><u title={s}>{d}</u>{#if check('t0', d)}<b>branch 0</b>{:else if check('t1', (s > 1))}<b>branch 1</b>{:else}<i>else</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let a = $state(1);
	let b = $state(0);
	let c = $state(0);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const tests = {
		get t0() { return check('t0', (a && b)); },
		get t1() { return check('t1', (b || c)); },
		get t2() { return check('t2', !a); },
		get t3() { return check('t3', (!c && b)); },
	};
	const steps = [
		() => { c = 1; },
		() => { c = 0; },
		() => { a = 0; },
		() => { b = 1; },
		() => { a = 1; },
		() => { c = 2; },
		() => { b = 0; },
		() => { a = 0; c = 0; },
		() => { a = 3; },
	];
	let step = 0;
</script>

<output>{#if tests.t0}<b>branch 0</b>{:else if tests.t1}<b>branch 1</b>{:else if tests.t2}<b>branch 2</b>{:else if tests.t3}<b>branch 3</b>{:else}<i>else</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

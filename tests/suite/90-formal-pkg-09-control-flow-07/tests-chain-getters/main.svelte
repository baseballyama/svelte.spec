<script>
	let a = $state(0);
	let b = $state('');
	let c = $state(null);
	let d = $state(1);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const tests = {
		get t0() { return check('t0', a); },
		get t1() { return check('t1', b); },
		get t2() { return check('t2', c); },
		get t3() { return check('t3', d); },
	};
	const steps = [
		() => { b = 'x'; },
		() => { c = 1; },
		() => { b = ''; },
		() => { d = 0; },
		() => { c = 0; },
		() => { a = 2; b = 'y'; },
		() => { a = NaN; d = 3; },
		() => { b = undefined; c = false; },
		() => { d = false; },
	];
	let step = 0;
</script>

<output>{#if tests.t0}<b>branch 0</b>{:else if tests.t1}<b>branch 1</b>{:else if tests.t2}<b>branch 2</b>{:else if tests.t3}<b>branch 3</b>{:else}<i>else</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let a = $state(1);
	let b = $state(0);
	let c = $state(1);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { b = 1; },
		() => { a = 2; },
		() => { a = 0; },
		() => { c = 0; },
		() => { b = 0; },
		() => { a = 1; },
		() => { c = 1; b = 2; },
		() => { a = 0; c = 0; },
	];
	let step = 0;
</script>

<output>{#if check('a', a)}{#if check('b', b)}<b>b</b>{:else if check('ac', (a && c))}<b>ac</b>{/if}{:else}{#if check('c', c)}<i>c</i>{:else if check('b2', b)}<i>b2</i>{:else}<i>none</i>{/if}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

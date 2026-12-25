<script>
	let a = $state.raw(0n);
	let b = $state.raw(0n);
	const steps = [
		() => { a = Infinity; b = 0n; },
		() => { a = 0n; b = 0.5; },
		() => { a = null; b = 0n; },
		() => { a = 0n; b = null; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

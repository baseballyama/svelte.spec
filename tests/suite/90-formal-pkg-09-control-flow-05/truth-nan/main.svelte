<script>
	let a = $state.raw(NaN);
	let b = $state.raw(NaN);
	const steps = [
		() => { a = -1; b = NaN; },
		() => { a = NaN; b = true; },
		() => { a = undefined; b = NaN; },
		() => { a = NaN; b = undefined; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

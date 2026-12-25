<script>
	let a = $state.raw(0);
	let b = $state.raw(0);
	const steps = [
		() => { a = "false"; b = 0; },
		() => { a = 0; b = "0"; },
		() => { a = NaN; b = 0; },
		() => { a = 0; b = NaN; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

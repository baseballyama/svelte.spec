<script>
	let a = $state.raw(false);
	let b = $state.raw("false");
	const steps = [
		() => { a = false; b = "0"; },
		() => { a = false; b = " "; },
		() => { a = false; b = 0.5; },
		() => { a = false; b = -1; },
		() => { a = false; b = true; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

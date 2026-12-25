<script>
	let a = $state.raw("");
	let b = $state.raw("");
	const steps = [
		() => { a = () => {}; b = ""; },
		() => { a = ""; b = Symbol(); },
		() => { a = false; b = ""; },
		() => { a = ""; b = false; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

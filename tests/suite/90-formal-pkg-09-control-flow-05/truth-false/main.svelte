<script>
	let a = $state.raw(false);
	let b = $state.raw(false);
	const steps = [
		() => { a = []; b = false; },
		() => { a = false; b = {}; },
		() => { a = 0n; b = false; },
		() => { a = false; b = 0n; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

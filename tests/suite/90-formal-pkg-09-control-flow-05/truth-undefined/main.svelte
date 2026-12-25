<script>
	let a = $state.raw(undefined);
	let b = $state.raw(undefined);
	const steps = [
		() => { a = { length: 0 }; b = undefined; },
		() => { a = undefined; b = []; },
		() => { a = -0; b = undefined; },
		() => { a = undefined; b = -0; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>

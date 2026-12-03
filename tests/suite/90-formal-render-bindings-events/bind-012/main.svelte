<script>
	let value = $state("x");
	const steps = [
		() => { value = "zz"; },
		() => { value = ""; },
		() => { value = "zz"; },
		() => { value = 4; },
		() => { value = "zz"; },
	];
	let step = 0;
</script>

<div contenteditable="true" bind:textContent={value}>child</div>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>

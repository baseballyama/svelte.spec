<script>
	let value = $state("abc");
	const steps = [
	];
	let step = 0;
</script>

<div contenteditable="true" bind:textContent={value}>child</div>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>

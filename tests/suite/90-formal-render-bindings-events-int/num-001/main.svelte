<script>
	let value = $state("abc");
	const steps = [
		() => (value = "1.5"),
		() => (value = 0.5),
		() => (value = 0.5),
		() => (value = 2),
	];
	let step = 0;
	// the bound value in the form of the model: a Number in hundredths, { str }, null or { undefined };
	// NaN, which the model never binds, as { nan: true }, so that it differs from null
	const form = (v) =>
		v === undefined ? { undefined: true } : typeof v === 'string' ? { str: v } : typeof v === 'number' ? (Number.isNaN(v) ? { nan: true } : Math.round(v * 100)) : v;
</script>

<video bind:playbackRate={value}></video>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(form(value))}</output>

<script>
	let x = $state(10);
	let c = $state("");
	const steps = [
		() => { c = true; },
		() => { c = 2; },
		() => { x = 2; c = 0; },
		() => {},
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : b)(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

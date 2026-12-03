<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => { x = 3; c = false; },
		() => { c = true; },
		() => { x = 1; },
		() => { c = 0; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : null)?.(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

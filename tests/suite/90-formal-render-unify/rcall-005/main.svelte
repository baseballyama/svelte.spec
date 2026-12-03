<script>
	let x = $state(1);
	let c = $state(false);
	const steps = [
		() => { x = 2; c = true; },
		() => { x = 3; },
		() => { c = 1; },
		() => { x = 2; c = ""; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : b)(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

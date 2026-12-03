<script>
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => { x = 10; c = false; },
		() => { x = 1; c = ""; },
		() => { c = 1; },
		() => { x = 2; c = 0; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : b)(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

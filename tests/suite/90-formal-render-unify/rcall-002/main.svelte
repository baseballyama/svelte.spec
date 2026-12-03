<script>
	let x = $state(2);
	let c = $state("");
	const steps = [
		() => { x = 10; },
		() => { x = 2; c = false; },
		() => { x = 10; },
		() => { x = 1; c = 0; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : b)(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

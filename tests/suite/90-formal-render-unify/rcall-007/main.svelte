<script>
	let x = $state(10);
	let c = $state("");
	const steps = [
		() => {},
		() => { x = 3; c = 1; },
		() => { c = 2; },
		() => { x = 10; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : null)?.(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

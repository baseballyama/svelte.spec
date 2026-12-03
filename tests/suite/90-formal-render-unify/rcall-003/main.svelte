<script>
	let x = $state(2);
	let c = $state(0);
	const steps = [
		() => { x = 3; },
		() => { c = false; },
		() => { c = 2; },
		() => { x = 10; c = false; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : null)?.(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

<script>
	let x = $state(1);
	let c = $state(0);
	const steps = [
		() => { c = ""; },
		() => { x = 2; },
		() => { c = 0; },
		() => { c = 1; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : null)?.(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

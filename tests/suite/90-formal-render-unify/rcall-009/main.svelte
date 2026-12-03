<script>
	let x = $state(10);
	let c = $state(1);
	const steps = [
		() => { x = 1; c = 2; },
		() => {},
		() => { x = 10; c = ""; },
		() => { c = 2; },
	];
	let step = 0;
</script>

<output>{#snippet a(v)}<b>A{v}</b>{/snippet}{#snippet b(v)}<i>B{v}</i>{/snippet}{@render (c ? a : b)(x)}</output>
<button onclick={() => steps[step++]()}>next</button>

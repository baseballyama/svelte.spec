<script>
	let w = $state();
	let d = $state();
	let b = $state();
	let ok = $state('pending');
	$effect(() => {
		ok = `${w === window} ${d === document} ${b === document.body}`;
	});
</script>

<svelte:window bind:this={w} />
<svelte:document bind:this={d} />
<svelte:body bind:this={b} />
<output>{ok}</output>

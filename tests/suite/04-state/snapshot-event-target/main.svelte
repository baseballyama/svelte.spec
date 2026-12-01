<script>
	let element = $state();
	let same = $state('?');

	$effect(() => {
		const copy = $state.snapshot({ element });
		same = String(copy.element === element);
	});
</script>

<p bind:this={element}>{same}</p>

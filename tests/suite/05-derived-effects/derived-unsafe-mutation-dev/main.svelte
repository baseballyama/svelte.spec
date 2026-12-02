<script>
	let show = $state(false);
	let external = $state({ v: 1 });
	const throws = $derived.by(() => {
		external.v = 2;
		return external.v;
	});
</script>

<button onclick={() => (show = true)}>external</button>
{#if show}{throws}{/if}

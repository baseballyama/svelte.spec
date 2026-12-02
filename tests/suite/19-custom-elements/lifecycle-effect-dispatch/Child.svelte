<svelte:options customElement="ce-t-effect-dispatch" />

<script>
	$effect(() => {
		$host().dispatchEvent(new CustomEvent('change', { bubbles: true }));
	});
</script>

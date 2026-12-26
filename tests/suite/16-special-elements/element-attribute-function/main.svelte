<script>
	const fn = () => 1;
</script>

<svelte:element this={'div'} data-f={fn}></svelte:element>
<div {...{}} data-f={fn}></div>

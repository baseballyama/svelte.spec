<script>
	let props = $state({ disabled: true, type: 'button', 'data-named': 'foo' });
	let disabled = $state(false);
</script>

<svelte:element this={'button'} {...props}>spread</svelte:element>
<svelte:element this={'button'} {disabled}>bool</svelte:element>
<p onclick={() => { props = { type: "submit" }; disabled = true; }}>change</p>

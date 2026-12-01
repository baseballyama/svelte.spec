<script>
	const props = { on: () => console.log('spread empty') };
</script>

<div id="a" {...props}></div>
<svelte:element this={'div'} id="b" on={() => console.log('svelte:element empty')}></svelte:element>

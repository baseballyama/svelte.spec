<script>
	const list = ['a', 'b'];
</script>

<svelte:element this={'p'} class="{list}" class:x={true}></svelte:element>
<svelte:element this={'p'} class="{list}"></svelte:element>

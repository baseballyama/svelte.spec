<svelte:options runes />
<script>
	let c = $state(1);
</script>

<svelte:element this={"div"} a=b{c}></svelte:element>

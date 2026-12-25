<!-- svelte-ignore script_unknown_attribute -->
<script foo>
	let a = 1;
</script>
<!-- svelte-ignore element_implicitly_closed -->
<div><p>a<div></div></div>
<!-- svelte-ignore svelte_element_invalid_this -->
<svelte:element this="div">{a}</svelte:element>

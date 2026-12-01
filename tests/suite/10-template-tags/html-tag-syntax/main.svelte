<script>
	let a = $state('<b>x</b>');
</script>

{@html a}{@html a + '<i>y</i>'}{@html `<p>${a}</p>`}
<div>{@html (a, a)}</div>

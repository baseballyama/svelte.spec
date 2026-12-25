<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<img alt>
<img alt={x}>
<img alt="photo {x}">
<img alt={'photo'}>
<img ALT="photo">
<img title="photo" alt="">
<img aria-label="photo" alt="a">
<img alt="photo" aria-hidden="true">
<img alt="photo" aria-hidden>
<img alt="photo" {...rest}>
<area alt="photo">
<input alt="photo">
<svelte:element this={tag} alt="photo">x</svelte:element>
<image alt="photo">x</image>
<input type="image" alt="photo">

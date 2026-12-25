<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<input type="IMAGE">
<input type="image ">
<input type={x}>
<input type={'image'}>
<input type="{x}">
<input type>
<input type="">
<input TYPE="image">
<input type="submit">
<input>
<input type="image" alt>
<input type="image" alt="">
<input type="image" alt={x}>
<input type="image" alt="a">
<input type="image" aria-label>
<input type="image" aria-label="">
<input type="image" aria-label={x}>
<input type="image" aria-label="a">
<input type="image" aria-labelledby>
<input type="image" aria-labelledby="">
<input type="image" aria-labelledby={x}>
<input type="image" aria-labelledby="a">
<input type="image" {...rest}>
<button type="image">x</button>
<svelte:element this={tag} type="image">x</svelte:element>
<my-element type="image">x</my-element>

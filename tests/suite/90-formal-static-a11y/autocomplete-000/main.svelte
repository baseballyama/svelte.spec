<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="text" autocomplete="">
<input type="text" autocomplete=" ">
<input type="text" autocomplete="on">
<input type="text" autocomplete="ON">
<input type="text" autocomplete="off">
<input type="text" autocomplete="name">
<input type="text" autocomplete="section-a name">
<input type="text" autocomplete="section-a shipping street-address">
<input type="text" autocomplete="billing tel">
<input type="text" autocomplete="home tel">
<input type="text" autocomplete="work email webauthn">
<input type="text" autocomplete="name webauthn">
<input type="text" autocomplete="webauthn">
<input type="text" autocomplete="shipping">
<input type="text" autocomplete="section-x">
<input type="text" autocomplete>
<input type="text" autocomplete={x}>
<input autocomplete="foo">
<input type={x} autocomplete="foo" {...x}>
<div autocomplete="foo">x</div>

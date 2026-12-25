<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<input type="text" autocomplete="NAME">
<input type="text" autocomplete="Shipping Home TEL WebAuthn">
<input type="text" autocomplete="SECTION-A name">
<input type="text" autocomplete="nic&#x212A;name">
<input type="text" autocomplete="wor&#x212A; tel">
<input type="text" autocomplete="na&#x4D;e">
<input type="text" autocomplete=" name ">
<input type="text" autocomplete=" ">
<input type="text" autocomplete="
	">
<input type="text" autocomplete="&nbsp;">
<input type="text" autocomplete="home  tel">
<input type="text" autocomplete="home	tel">
<input type="text" autocomplete="home
	tel">
<input type="text" autocomplete="home&nbsp;tel">
<input type="text" autocomplete="home&#x3000;tel">
<input type="text" autocomplete="&#xFEFF;name&#x2028;">

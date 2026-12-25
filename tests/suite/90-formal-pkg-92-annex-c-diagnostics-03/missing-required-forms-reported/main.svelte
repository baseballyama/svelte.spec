<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<area {@attach f}>
<area aria-hidden="true">
<area role="none">
<area hidden>
<html {@attach f}></html>
<html aria-hidden="true"></html>
<html role="none"></html>
<html hidden></html>
<iframe {@attach f}>x</iframe>
<iframe aria-hidden="true">x</iframe>
<iframe role="none">x</iframe>
<iframe hidden>x</iframe>
<img {@attach f}>
<img aria-hidden="true">
<img role="none">
<img hidden>
<object {@attach f}>x</object>
<object aria-hidden="true">x</object>
<object role="none">x</object>
<object hidden>x</object>

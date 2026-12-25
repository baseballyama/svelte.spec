<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<area alt>
<area alt="">
<area alt="a">
<area alt="{x}">
<area alt=" ">
<area {...rest}>
<html lang></html>
<html lang=""></html>
<html lang="a"></html>
<html lang="{x}"></html>
<html lang=" "></html>
<html {...rest}></html>
<iframe title>x</iframe>
<iframe title="">x</iframe>
<iframe title="a">x</iframe>
<iframe title="{x}">x</iframe>
<iframe title=" ">x</iframe>
<iframe {...rest}>x</iframe>
<img alt>
<img alt="">
<img alt="a">
<img alt="{x}">
<img alt=" ">
<img {...rest}>
<object aria-label>x</object>
<object aria-label="">x</object>
<object aria-label="a">x</object>
<object aria-label="{x}">x</object>
<object aria-label=" ">x</object>
<object {...rest}>x</object>

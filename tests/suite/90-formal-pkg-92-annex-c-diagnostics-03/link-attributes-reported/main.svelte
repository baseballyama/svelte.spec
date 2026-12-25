<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<a href=#>x</a>
<a href='#'>x</a>
<a xlink:href="#">x</a>
<a xlink:href="">x</a>
<a xlink:href="javascript:">x</a>
<a href="#" xlink:href="/">x</a>
<a xlink:href="/" href="">x</a>
<a href="#" {...rest}>x</a>
<a href="#" id="i">x</a>
<a href="#" aria-disabled="true">x</a>
<a href="#" role="button">x</a>
<a href="#" onclick={f}>x</a>

<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<a href>x</a>
<a href={x}>x</a>
<a href="{x}">x</a>
<a href="#{x}">x</a>
<a href={'#'}>x</a>
<a xlink:href="/">x</a>
<a xlink:href>x</a>
<a xlink:href={x}>x</a>
<a href="/" xlink:href="#">x</a>
<a xlink:href="#" href="/">x</a>
<a href={x} xlink:href="#">x</a>
<a href xlink:href="#">x</a>
<a HREF="#" xlink:href="/">x</a>
<a HREF="#">x</a>
<a xlink:HREF="#">x</a>
<a xlink:hrefs="#">x</a>
<a {...rest}>x</a>
<a title="#">x</a>
<a id="#">x</a>

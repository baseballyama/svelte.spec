<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<a aria-disabled="true">x</a>
<a aria-disabled="true" id="">x</a>
<a href>x</a>
<a href="">x</a>
<a href={x}>x</a>
<a xlink:href>x</a>
<a xlink:href="">x</a>
<a xlink:href={x}>x</a>
<a {...rest}>x</a>
<a id="" {...rest}>x</a>

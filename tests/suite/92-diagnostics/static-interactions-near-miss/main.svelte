<script>
	function f() {}
</script>

<div onfocus={f}></div>
<div role="presentation" onmouseenter={f}></div>
<div role={r} onmouseenter={f}></div>
<div role="tooltip" onmouseenter={f}></div>
<div aria-hidden="true" onmouseenter={f}></div>
<div {...rest} onmouseenter={f}></div>
<a href="/" onmouseenter={f}>x</a>
<div role onmouseenter={f}></div>

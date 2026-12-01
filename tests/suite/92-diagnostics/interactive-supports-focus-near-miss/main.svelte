<script>
	function f() {}
</script>

<div role="button" tabindex="-1" onkeypress={f}></div>
<div role="button" aria-disabled="true" onkeypress={f}></div>
<div role="button" disabled onkeypress={f}></div>
<div role="button" aria-hidden="true" onkeypress={f}></div>
<div role="button" {...rest} onkeypress={f}></div>
<button onkeypress={f}>x</button>
<div role="button" onfocus={f}></div>

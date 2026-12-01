<script>
	function f() {}
</script>

<ul>
	<li onmouseenter={f}>x</li>
	<li contenteditable onkeydown={f}>x</li>
	<li aria-hidden="true" onmousedown={f}>x</li>
	<li role="presentation" onmousedown={f}>x</li>
	<li {...rest} onmousedown={f}>x</li>
</ul>
<div role="listitem" contenteditable onkeydown={f}></div>

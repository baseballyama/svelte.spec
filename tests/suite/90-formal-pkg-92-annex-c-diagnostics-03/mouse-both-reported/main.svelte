<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<b onmouseover={f} onmouseout={f} onfocus={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocusin={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocus={f} onfocusin={f}>x</b>
<b onmouseover={f} onmouseout={f} onblur={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocusout={f}>x</b>
<b onmouseover={f} onmouseout={f} onblur={f} onfocusout={f}>x</b>

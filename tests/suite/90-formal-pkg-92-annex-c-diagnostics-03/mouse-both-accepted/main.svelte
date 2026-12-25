<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<b onmouseover={f} onmouseout={f} onfocus={f} onblur={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocusin={f} onblur={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocus={f} onfocusin={f} onblur={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocus={f} onfocusout={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocusin={f} onfocusout={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocus={f} onfocusin={f} onfocusout={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocus={f} onblur={f} onfocusout={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocusin={f} onblur={f} onfocusout={f}>x</b>
<b onmouseover={f} onmouseout={f} onfocus={f} onfocusin={f} onblur={f} onfocusout={f}>x</b>

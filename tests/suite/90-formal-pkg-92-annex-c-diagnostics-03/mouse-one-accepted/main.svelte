<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<b onmouseover={f} onfocus={f}>x</b>
<b onmouseover={f} onfocusin={f}>x</b>
<b onmouseover={f} onfocus={f} onfocusin={f}>x</b>
<b onmouseover={f} onfocus={f} onblur={f}>x</b>
<b onmouseover={f} onfocusin={f} onblur={f}>x</b>
<b onmouseover={f} onfocus={f} onfocusin={f} onblur={f}>x</b>
<b onmouseover={f} onfocus={f} onfocusout={f}>x</b>
<b onmouseover={f} onfocusin={f} onfocusout={f}>x</b>
<b onmouseover={f} onfocus={f} onfocusin={f} onfocusout={f}>x</b>
<b onmouseover={f} onfocus={f} onblur={f} onfocusout={f}>x</b>
<b onmouseover={f} onfocusin={f} onblur={f} onfocusout={f}>x</b>
<b onmouseover={f} onfocus={f} onfocusin={f} onblur={f} onfocusout={f}>x</b>
<b onmouseout={f} onblur={f}>x</b>
<b onmouseout={f} onfocus={f} onblur={f}>x</b>
<b onmouseout={f} onfocusin={f} onblur={f}>x</b>
<b onmouseout={f} onfocus={f} onfocusin={f} onblur={f}>x</b>
<b onmouseout={f} onfocusout={f}>x</b>
<b onmouseout={f} onfocus={f} onfocusout={f}>x</b>
<b onmouseout={f} onfocusin={f} onfocusout={f}>x</b>
<b onmouseout={f} onfocus={f} onfocusin={f} onfocusout={f}>x</b>
<b onmouseout={f} onblur={f} onfocusout={f}>x</b>
<b onmouseout={f} onfocus={f} onblur={f} onfocusout={f}>x</b>
<b onmouseout={f} onfocusin={f} onblur={f} onfocusout={f}>x</b>
<b onmouseout={f} onfocus={f} onfocusin={f} onblur={f} onfocusout={f}>x</b>

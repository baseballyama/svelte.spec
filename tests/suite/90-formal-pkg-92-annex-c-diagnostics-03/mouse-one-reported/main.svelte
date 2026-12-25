<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<b onmouseover={f}>x</b>
<b onmouseover={f} onblur={f}>x</b>
<b onmouseover={f} onfocusout={f}>x</b>
<b onmouseover={f} onblur={f} onfocusout={f}>x</b>
<b onmouseout={f}>x</b>
<b onmouseout={f} onfocus={f}>x</b>
<b onmouseout={f} onfocusin={f}>x</b>
<b onmouseout={f} onfocus={f} onfocusin={f}>x</b>

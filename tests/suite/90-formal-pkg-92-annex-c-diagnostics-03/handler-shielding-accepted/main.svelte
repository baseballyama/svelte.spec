<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div onclick={f} onkeydown={f}>x</div>
<div onclick={f} onkeyup={f}>x</div>
<div onclick={f} onkeypress={f}>x</div>
<b onmouseover={f} onfocus={f}>x</b>
<b onmouseover={f} onfocusin={f}>x</b>
<b onmouseout={f} onblur={f}>x</b>
<b onmouseout={f} onfocusout={f}>x</b>

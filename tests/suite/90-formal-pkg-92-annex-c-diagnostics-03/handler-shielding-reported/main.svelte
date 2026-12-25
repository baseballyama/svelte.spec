<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div onclick={f} onKeydown={f}>x</div>
<div onclick={f} onkeyupcapture={f}>x</div>
<div onclick={f} onKEYPRESS={f}>x</div>
<b onmouseover={f} onFocus={f}>x</b>
<b onmouseover={f} onfocuscapture={f}>x</b>
<b onmouseover={f} onfocusincapture={f}>x</b>
<b onmouseout={f} onBlur={f}>x</b>
<b onmouseout={f} onblurcapture={f}>x</b>
<b onmouseout={f} onFocusout={f}>x</b>

<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<li onkeypress={f}>x</li>
<li onkeydown={f}>x</li>
<li onkeyup={f}>x</li>
<li onclick={f}>x</li>
<li onmousedown={f}>x</li>
<li onmouseup={f}>x</li>

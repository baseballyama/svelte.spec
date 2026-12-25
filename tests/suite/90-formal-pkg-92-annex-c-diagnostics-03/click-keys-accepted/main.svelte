<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div onclick={f} onkeypress={f}>x</div>
<div onclick={f} onkeydown={f}>x</div>
<div onclick={f} onkeyup={f}>x</div>

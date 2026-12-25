<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<li role="NOTE" onmousedown={f}>x</li>
<li role="note button" onmousedown={f}>x</li>
<li role="widget note none" onmousedown={f}>x</li>
<li role=" note" onmousedown={f}>x</li>
<li ROLE="link" onmousedown={f}>x</li>
<li onmousedown={f}>x</li>

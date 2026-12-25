<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<li role="switch checkbox" onmousedown={f}>x</li>
<li role="button link" onmousedown={f}>x</li>
<li role="none button" onmousedown={f}>x</li>
<li role="button none" onmousedown={f}>x</li>
<li role="bogus none" onmousedown={f}>x</li>
<li role="widget none" onmousedown={f}>x</li>
<li role="bogus widget" onmousedown={f}>x</li>
<li role="widget bogus" onmousedown={f}>x</li>
<li role="widget" onmousedown={f}>x</li>
<li role=" widget" onmousedown={f}>x</li>
<li role="WIDGET" onmousedown={f}>x</li>
<li role="NONE" onmousedown={f}>x</li>
<li role="none" onmousedown={f}>x</li>
<li role="bogus" onmousedown={f}>x</li>
<li role="Bogus link" onmousedown={f}>x</li>
<li role="generic button" onmousedown={f}>x</li>
<li role="button note" onmousedown={f}>x</li>
<li role="presentation note" onmousedown={f}>x</li>
<li role="generic" onmousedown={f}>x</li>
<li role="window" onmousedown={f}>x</li>
<li role="" onmousedown={f}>x</li>
<li role=" " onmousedown={f}>x</li>
<li role="link&#xA0;note" onmousedown={f}>x</li>
<li role="note&#xA0;link" onmousedown={f}>x</li>
<li role onmousedown={f}>x</li>
<li role={x} onmousedown={f}>x</li>
<li role="link {x}" onmousedown={f}>x</li>

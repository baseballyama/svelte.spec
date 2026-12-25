<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="switch checkbox" onkeyup={f}>x</div>
<div role="button link" onkeyup={f}>x</div>
<div role="none button" onkeyup={f}>x</div>
<div role="button none" onkeyup={f}>x</div>
<div role="bogus none" onkeyup={f}>x</div>
<div role="widget none" onkeyup={f}>x</div>
<div role="widget" onkeyup={f}>x</div>
<div role="NONE" onkeyup={f}>x</div>
<div role="none" onkeyup={f}>x</div>
<div role="NOTE" onkeyup={f}>x</div>
<div role="Bogus link" onkeyup={f}>x</div>
<div role="note button" onkeyup={f}>x</div>
<div role="button note" onkeyup={f}>x</div>
<div role="presentation note" onkeyup={f}>x</div>
<div role="window" onkeyup={f}>x</div>
<div role="widget note none" onkeyup={f}>x</div>
<div role=" note" onkeyup={f}>x</div>
<div role onkeyup={f}>x</div>
<div role={x} onkeyup={f}>x</div>
<div role="link {x}" onkeyup={f}>x</div>

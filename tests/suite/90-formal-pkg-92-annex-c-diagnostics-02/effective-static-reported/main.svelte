<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="bogus widget" onkeyup={f}>x</div>
<div role="widget bogus" onkeyup={f}>x</div>
<div role=" widget" onkeyup={f}>x</div>
<div role="WIDGET" onkeyup={f}>x</div>
<div role="bogus" onkeyup={f}>x</div>
<div role="generic button" onkeyup={f}>x</div>
<div role="generic" onkeyup={f}>x</div>
<div role="" onkeyup={f}>x</div>
<div role=" " onkeyup={f}>x</div>
<div role="link&#xA0;note" onkeyup={f}>x</div>
<div role="note&#xA0;link" onkeyup={f}>x</div>
<div ROLE="link" onkeyup={f}>x</div>
<div onkeyup={f}>x</div>

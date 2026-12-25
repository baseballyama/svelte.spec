<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="switch checkbox" onclick={f}>x</div>
<div role="button link" onclick={f}>x</div>
<div role="button none" onclick={f}>x</div>
<div role="bogus widget" onclick={f}>x</div>
<div role="widget bogus" onclick={f}>x</div>
<div role="widget" onclick={f}>x</div>
<div role=" widget" onclick={f}>x</div>
<div role="WIDGET" onclick={f}>x</div>
<div role="NOTE" onclick={f}>x</div>
<div role="bogus" onclick={f}>x</div>
<div role="Bogus link" onclick={f}>x</div>
<div role="generic button" onclick={f}>x</div>
<div role="note button" onclick={f}>x</div>
<div role="button note" onclick={f}>x</div>
<div role="generic" onclick={f}>x</div>
<div role="window" onclick={f}>x</div>
<div role="widget note none" onclick={f}>x</div>
<div role="" onclick={f}>x</div>
<div role=" " onclick={f}>x</div>
<div role=" note" onclick={f}>x</div>
<div role="link&#xA0;note" onclick={f}>x</div>
<div role="note&#xA0;link" onclick={f}>x</div>
<div ROLE="link" onclick={f}>x</div>
<div onclick={f}>x</div>

<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="none button" onclick={f}>x</div>
<div role="bogus none" onclick={f}>x</div>
<div role="widget none" onclick={f}>x</div>
<div role="NONE" onclick={f}>x</div>
<div role="none" onclick={f}>x</div>
<div role="presentation note" onclick={f}>x</div>
<div role onclick={f}>x</div>
<div role={x} onclick={f}>x</div>
<div role="link {x}" onclick={f}>x</div>

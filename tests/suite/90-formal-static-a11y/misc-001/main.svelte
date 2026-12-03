<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<div onclick="{f}">x</div>
<div {onclick}>x</div>
<div onclick={() => {}}>x</div>
<div onclick={f} onkeyup={f}>x</div>
<div onmouseover={f} onfocusin={f}>x</div>
<div onmouseout={f} onfocusout={f}>x</div>

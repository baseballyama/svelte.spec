<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-live="off">x</div>
<div aria-live="POLITE">x</div>
<div aria-live="assertive">x</div>
<div aria-live="polite">x</div>
<div aria-live={''}>x</div>
<div aria-live="{x}">x</div>

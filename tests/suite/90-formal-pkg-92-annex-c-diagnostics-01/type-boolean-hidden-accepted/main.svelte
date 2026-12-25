<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-hidden="true">x</div>
<div aria-hidden="false">x</div>
<div aria-hidden="&#116;rue">x</div>
<div aria-hidden=true>x</div>
<div aria-hidden={''}>x</div>
<div aria-hidden="{x}">x</div>

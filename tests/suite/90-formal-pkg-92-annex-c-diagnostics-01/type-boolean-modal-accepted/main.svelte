<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-modal="true">x</div>
<div aria-modal="false">x</div>
<div aria-modal="&#116;rue">x</div>
<div aria-modal=true>x</div>
<div aria-modal={''}>x</div>
<div aria-modal="{x}">x</div>

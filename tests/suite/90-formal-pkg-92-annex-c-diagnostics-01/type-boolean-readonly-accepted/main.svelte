<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-readonly="true">x</div>
<div aria-readonly="false">x</div>
<div aria-readonly="&#116;rue">x</div>
<div aria-readonly=true>x</div>
<div aria-readonly={''}>x</div>
<div aria-readonly="{x}">x</div>

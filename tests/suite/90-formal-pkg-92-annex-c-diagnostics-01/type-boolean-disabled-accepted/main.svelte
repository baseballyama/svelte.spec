<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-disabled="true">x</div>
<div aria-disabled="false">x</div>
<div aria-disabled="&#116;rue">x</div>
<div aria-disabled=true>x</div>
<div aria-disabled={''}>x</div>
<div aria-disabled="{x}">x</div>

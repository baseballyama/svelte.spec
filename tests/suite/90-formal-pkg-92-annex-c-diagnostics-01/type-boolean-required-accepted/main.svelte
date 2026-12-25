<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-required="true">x</div>
<div aria-required="false">x</div>
<div aria-required="&#116;rue">x</div>
<div aria-required=true>x</div>
<div aria-required={''}>x</div>
<div aria-required="{x}">x</div>

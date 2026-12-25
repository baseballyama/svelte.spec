<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-atomic="true">x</div>
<div aria-atomic="false">x</div>
<div aria-atomic="&#116;rue">x</div>
<div aria-atomic=true>x</div>
<div aria-atomic={''}>x</div>
<div aria-atomic="{x}">x</div>

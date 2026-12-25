<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-selected="true">x</div>
<div aria-selected="false">x</div>
<div aria-selected="&#116;rue">x</div>
<div aria-selected=true>x</div>
<div aria-selected={''}>x</div>
<div aria-selected="{x}">x</div>

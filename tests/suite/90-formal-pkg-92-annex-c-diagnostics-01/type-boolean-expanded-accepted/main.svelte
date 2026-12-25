<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-expanded="true">x</div>
<div aria-expanded="false">x</div>
<div aria-expanded="&#116;rue">x</div>
<div aria-expanded=true>x</div>
<div aria-expanded={''}>x</div>
<div aria-expanded="{x}">x</div>

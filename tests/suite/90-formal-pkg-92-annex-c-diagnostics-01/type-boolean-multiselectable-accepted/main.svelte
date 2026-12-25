<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-multiselectable="true">x</div>
<div aria-multiselectable="false">x</div>
<div aria-multiselectable="&#116;rue">x</div>
<div aria-multiselectable=true>x</div>
<div aria-multiselectable={''}>x</div>
<div aria-multiselectable="{x}">x</div>

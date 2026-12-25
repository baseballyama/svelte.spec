<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-checked="true">x</div>
<div aria-checked="false">x</div>
<div aria-checked="mixed">x</div>
<div aria-checked="&#116;rue">x</div>
<div aria-checked=true>x</div>
<div aria-checked={''}>x</div>
<div aria-checked="{x}">x</div>

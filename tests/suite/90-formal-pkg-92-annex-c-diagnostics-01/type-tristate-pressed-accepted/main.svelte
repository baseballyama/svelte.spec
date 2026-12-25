<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-pressed="true">x</div>
<div aria-pressed="false">x</div>
<div aria-pressed="mixed">x</div>
<div aria-pressed="&#116;rue">x</div>
<div aria-pressed=true>x</div>
<div aria-pressed={''}>x</div>
<div aria-pressed="{x}">x</div>

<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-multiline="true">x</div>
<div aria-multiline="false">x</div>
<div aria-multiline="&#116;rue">x</div>
<div aria-multiline=true>x</div>
<div aria-multiline={''}>x</div>
<div aria-multiline="{x}">x</div>

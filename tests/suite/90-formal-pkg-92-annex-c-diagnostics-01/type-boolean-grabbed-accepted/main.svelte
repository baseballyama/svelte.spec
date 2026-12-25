<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-grabbed="true">x</div>
<div aria-grabbed="false">x</div>
<div aria-grabbed="&#116;rue">x</div>
<div aria-grabbed=true>x</div>
<div aria-grabbed={''}>x</div>
<div aria-grabbed="{x}">x</div>

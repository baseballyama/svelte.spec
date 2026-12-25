<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-busy="true">x</div>
<div aria-busy="false">x</div>
<div aria-busy="&#116;rue">x</div>
<div aria-busy=true>x</div>
<div aria-busy={''}>x</div>
<div aria-busy="{x}">x</div>

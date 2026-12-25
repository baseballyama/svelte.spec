<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-invalid="false">x</div>
<div aria-invalid="True">x</div>
<div aria-invalid="grammar">x</div>
<div aria-invalid="spelling">x</div>
<div aria-invalid="true">x</div>
<div aria-invalid=true>x</div>
<div aria-invalid={''}>x</div>
<div aria-invalid="{x}">x</div>

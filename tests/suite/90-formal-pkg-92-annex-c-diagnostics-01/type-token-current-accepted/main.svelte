<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-current="page">x</div>
<div aria-current="PAGE">x</div>
<div aria-current="false">x</div>
<div aria-current="True">x</div>
<div aria-current="date">x</div>
<div aria-current="location">x</div>
<div aria-current="step">x</div>
<div aria-current="time">x</div>
<div aria-current="true">x</div>
<div aria-current=true>x</div>
<div aria-current={''}>x</div>
<div aria-current="{x}">x</div>

<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-controls=" ">x</div>
<div aria-controls="	">x</div>
<div aria-controls=" ">x</div>
<div aria-controls="true">x</div>
<div aria-controls="false">x</div>
<div aria-controls="mixed">x</div>
<div aria-controls="True">x</div>
<div aria-controls="FALSE">x</div>
<div aria-controls="Mixed">x</div>
<div aria-controls="true ">x</div>
<div aria-controls=" true">x</div>
<div aria-controls="&#116;rue">x</div>
<div aria-controls="0">x</div>
<div aria-controls="1">x</div>
<div aria-controls="undefined">x</div>
<div aria-controls="null">x</div>
<div aria-controls="a b">x</div>
<div aria-controls=true>x</div>
<div ARIA-CONTROLS="nope">x</div>
<div aria-controls={''}>x</div>
<div aria-controls="{x}">x</div>

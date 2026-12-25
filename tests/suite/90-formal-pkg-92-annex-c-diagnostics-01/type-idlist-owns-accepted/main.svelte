<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-owns=" ">x</div>
<div aria-owns="	">x</div>
<div aria-owns=" ">x</div>
<div aria-owns="true">x</div>
<div aria-owns="false">x</div>
<div aria-owns="mixed">x</div>
<div aria-owns="True">x</div>
<div aria-owns="FALSE">x</div>
<div aria-owns="Mixed">x</div>
<div aria-owns="true ">x</div>
<div aria-owns=" true">x</div>
<div aria-owns="&#116;rue">x</div>
<div aria-owns="0">x</div>
<div aria-owns="1">x</div>
<div aria-owns="undefined">x</div>
<div aria-owns="null">x</div>
<div aria-owns="a b">x</div>
<div aria-owns=true>x</div>
<div ARIA-OWNS="nope">x</div>
<div aria-owns={''}>x</div>
<div aria-owns="{x}">x</div>

<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-details=" ">x</div>
<div aria-details="	">x</div>
<div aria-details=" ">x</div>
<div aria-details="true">x</div>
<div aria-details="false">x</div>
<div aria-details="mixed">x</div>
<div aria-details="True">x</div>
<div aria-details="FALSE">x</div>
<div aria-details="Mixed">x</div>
<div aria-details="true ">x</div>
<div aria-details=" true">x</div>
<div aria-details="&#116;rue">x</div>
<div aria-details="0">x</div>
<div aria-details="1">x</div>
<div aria-details="undefined">x</div>
<div aria-details="null">x</div>
<div aria-details="a b">x</div>
<div aria-details=true>x</div>
<div ARIA-DETAILS="nope">x</div>
<div aria-details={''}>x</div>
<div aria-details="{x}">x</div>

<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-describedby=" ">x</div>
<div aria-describedby="	">x</div>
<div aria-describedby=" ">x</div>
<div aria-describedby="true">x</div>
<div aria-describedby="false">x</div>
<div aria-describedby="mixed">x</div>
<div aria-describedby="True">x</div>
<div aria-describedby="FALSE">x</div>
<div aria-describedby="Mixed">x</div>
<div aria-describedby="true ">x</div>
<div aria-describedby=" true">x</div>
<div aria-describedby="&#116;rue">x</div>
<div aria-describedby="0">x</div>
<div aria-describedby="1">x</div>
<div aria-describedby="undefined">x</div>
<div aria-describedby="null">x</div>
<div aria-describedby="a b">x</div>
<div aria-describedby=true>x</div>
<div ARIA-DESCRIBEDBY="nope">x</div>
<div aria-describedby={''}>x</div>
<div aria-describedby="{x}">x</div>

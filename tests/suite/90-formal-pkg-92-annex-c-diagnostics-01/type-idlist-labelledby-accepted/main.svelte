<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-labelledby=" ">x</div>
<div aria-labelledby="	">x</div>
<div aria-labelledby=" ">x</div>
<div aria-labelledby="true">x</div>
<div aria-labelledby="false">x</div>
<div aria-labelledby="mixed">x</div>
<div aria-labelledby="True">x</div>
<div aria-labelledby="FALSE">x</div>
<div aria-labelledby="Mixed">x</div>
<div aria-labelledby="true ">x</div>
<div aria-labelledby=" true">x</div>
<div aria-labelledby="&#116;rue">x</div>
<div aria-labelledby="0">x</div>
<div aria-labelledby="1">x</div>
<div aria-labelledby="undefined">x</div>
<div aria-labelledby="null">x</div>
<div aria-labelledby="a b">x</div>
<div aria-labelledby=true>x</div>
<div ARIA-LABELLEDBY="nope">x</div>
<div aria-labelledby={''}>x</div>
<div aria-labelledby="{x}">x</div>

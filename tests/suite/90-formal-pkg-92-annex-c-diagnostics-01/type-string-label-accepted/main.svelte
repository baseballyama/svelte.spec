<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-label=" ">x</div>
<div aria-label="	">x</div>
<div aria-label=" ">x</div>
<div aria-label="true">x</div>
<div aria-label="false">x</div>
<div aria-label="mixed">x</div>
<div aria-label="True">x</div>
<div aria-label="FALSE">x</div>
<div aria-label="Mixed">x</div>
<div aria-label="true ">x</div>
<div aria-label=" true">x</div>
<div aria-label="&#116;rue">x</div>
<div aria-label="0">x</div>
<div aria-label="1">x</div>
<div aria-label="undefined">x</div>
<div aria-label="null">x</div>
<div aria-label="a b">x</div>
<div aria-label=true>x</div>
<div ARIA-LABEL="nope">x</div>
<div aria-label={''}>x</div>
<div aria-label="{x}">x</div>

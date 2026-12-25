<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-placeholder=" ">x</div>
<div aria-placeholder="	">x</div>
<div aria-placeholder=" ">x</div>
<div aria-placeholder="true">x</div>
<div aria-placeholder="false">x</div>
<div aria-placeholder="mixed">x</div>
<div aria-placeholder="True">x</div>
<div aria-placeholder="FALSE">x</div>
<div aria-placeholder="Mixed">x</div>
<div aria-placeholder="true ">x</div>
<div aria-placeholder=" true">x</div>
<div aria-placeholder="&#116;rue">x</div>
<div aria-placeholder="0">x</div>
<div aria-placeholder="1">x</div>
<div aria-placeholder="undefined">x</div>
<div aria-placeholder="null">x</div>
<div aria-placeholder="a b">x</div>
<div aria-placeholder=true>x</div>
<div ARIA-PLACEHOLDER="nope">x</div>
<div aria-placeholder={''}>x</div>
<div aria-placeholder="{x}">x</div>

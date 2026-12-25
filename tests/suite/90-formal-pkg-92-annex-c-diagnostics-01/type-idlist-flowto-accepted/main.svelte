<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-flowto=" ">x</div>
<div aria-flowto="	">x</div>
<div aria-flowto=" ">x</div>
<div aria-flowto="true">x</div>
<div aria-flowto="false">x</div>
<div aria-flowto="mixed">x</div>
<div aria-flowto="True">x</div>
<div aria-flowto="FALSE">x</div>
<div aria-flowto="Mixed">x</div>
<div aria-flowto="true ">x</div>
<div aria-flowto=" true">x</div>
<div aria-flowto="&#116;rue">x</div>
<div aria-flowto="0">x</div>
<div aria-flowto="1">x</div>
<div aria-flowto="undefined">x</div>
<div aria-flowto="null">x</div>
<div aria-flowto="a b">x</div>
<div aria-flowto=true>x</div>
<div ARIA-FLOWTO="nope">x</div>
<div aria-flowto={''}>x</div>
<div aria-flowto="{x}">x</div>

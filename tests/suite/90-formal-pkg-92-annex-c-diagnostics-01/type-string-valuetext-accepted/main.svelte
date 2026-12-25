<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-valuetext=" ">x</div>
<div aria-valuetext="	">x</div>
<div aria-valuetext=" ">x</div>
<div aria-valuetext="true">x</div>
<div aria-valuetext="false">x</div>
<div aria-valuetext="mixed">x</div>
<div aria-valuetext="True">x</div>
<div aria-valuetext="FALSE">x</div>
<div aria-valuetext="Mixed">x</div>
<div aria-valuetext="true ">x</div>
<div aria-valuetext=" true">x</div>
<div aria-valuetext="&#116;rue">x</div>
<div aria-valuetext="0">x</div>
<div aria-valuetext="1">x</div>
<div aria-valuetext="undefined">x</div>
<div aria-valuetext="null">x</div>
<div aria-valuetext="a b">x</div>
<div aria-valuetext=true>x</div>
<div ARIA-VALUETEXT="nope">x</div>
<div aria-valuetext={''}>x</div>
<div aria-valuetext="{x}">x</div>

<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-errormessage=" ">x</div>
<div aria-errormessage="	">x</div>
<div aria-errormessage=" ">x</div>
<div aria-errormessage="true">x</div>
<div aria-errormessage="false">x</div>
<div aria-errormessage="mixed">x</div>
<div aria-errormessage="True">x</div>
<div aria-errormessage="FALSE">x</div>
<div aria-errormessage="Mixed">x</div>
<div aria-errormessage="true ">x</div>
<div aria-errormessage=" true">x</div>
<div aria-errormessage="&#116;rue">x</div>
<div aria-errormessage="0">x</div>
<div aria-errormessage="1">x</div>
<div aria-errormessage="undefined">x</div>
<div aria-errormessage="null">x</div>
<div aria-errormessage="a b">x</div>
<div aria-errormessage=true>x</div>
<div ARIA-ERRORMESSAGE="nope">x</div>
<div aria-errormessage={''}>x</div>
<div aria-errormessage="{x}">x</div>

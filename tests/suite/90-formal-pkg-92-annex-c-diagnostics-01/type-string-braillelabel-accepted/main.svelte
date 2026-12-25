<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-braillelabel=" ">x</div>
<div aria-braillelabel="	">x</div>
<div aria-braillelabel=" ">x</div>
<div aria-braillelabel="true">x</div>
<div aria-braillelabel="false">x</div>
<div aria-braillelabel="mixed">x</div>
<div aria-braillelabel="True">x</div>
<div aria-braillelabel="FALSE">x</div>
<div aria-braillelabel="Mixed">x</div>
<div aria-braillelabel="true ">x</div>
<div aria-braillelabel=" true">x</div>
<div aria-braillelabel="&#116;rue">x</div>
<div aria-braillelabel="0">x</div>
<div aria-braillelabel="1">x</div>
<div aria-braillelabel="undefined">x</div>
<div aria-braillelabel="null">x</div>
<div aria-braillelabel="a b">x</div>
<div aria-braillelabel=true>x</div>
<div ARIA-BRAILLELABEL="nope">x</div>
<div aria-braillelabel={''}>x</div>
<div aria-braillelabel="{x}">x</div>

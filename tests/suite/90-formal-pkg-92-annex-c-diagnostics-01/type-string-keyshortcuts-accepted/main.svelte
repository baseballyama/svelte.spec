<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-keyshortcuts=" ">x</div>
<div aria-keyshortcuts="	">x</div>
<div aria-keyshortcuts=" ">x</div>
<div aria-keyshortcuts="true">x</div>
<div aria-keyshortcuts="false">x</div>
<div aria-keyshortcuts="mixed">x</div>
<div aria-keyshortcuts="True">x</div>
<div aria-keyshortcuts="FALSE">x</div>
<div aria-keyshortcuts="Mixed">x</div>
<div aria-keyshortcuts="true ">x</div>
<div aria-keyshortcuts=" true">x</div>
<div aria-keyshortcuts="&#116;rue">x</div>
<div aria-keyshortcuts="0">x</div>
<div aria-keyshortcuts="1">x</div>
<div aria-keyshortcuts="undefined">x</div>
<div aria-keyshortcuts="null">x</div>
<div aria-keyshortcuts="a b">x</div>
<div aria-keyshortcuts=true>x</div>
<div ARIA-KEYSHORTCUTS="nope">x</div>
<div aria-keyshortcuts={''}>x</div>
<div aria-keyshortcuts="{x}">x</div>

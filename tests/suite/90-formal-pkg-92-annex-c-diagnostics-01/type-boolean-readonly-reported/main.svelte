<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-readonly="">x</div>
<div aria-readonly=" ">x</div>
<div aria-readonly="	">x</div>
<div aria-readonly=" ">x</div>
<div aria-readonly="mixed">x</div>
<div aria-readonly="True">x</div>
<div aria-readonly="FALSE">x</div>
<div aria-readonly="Mixed">x</div>
<div aria-readonly="true ">x</div>
<div aria-readonly=" true">x</div>
<div aria-readonly="0">x</div>
<div aria-readonly="1">x</div>
<div aria-readonly="undefined">x</div>
<div aria-readonly="null">x</div>
<div aria-readonly="a b">x</div>
<div aria-readonly>x</div>
<div aria-readonly=''>x</div>
<div ARIA-READONLY="nope">x</div>

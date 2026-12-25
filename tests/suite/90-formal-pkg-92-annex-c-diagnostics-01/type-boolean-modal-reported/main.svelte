<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-modal="">x</div>
<div aria-modal=" ">x</div>
<div aria-modal="	">x</div>
<div aria-modal=" ">x</div>
<div aria-modal="mixed">x</div>
<div aria-modal="True">x</div>
<div aria-modal="FALSE">x</div>
<div aria-modal="Mixed">x</div>
<div aria-modal="true ">x</div>
<div aria-modal=" true">x</div>
<div aria-modal="0">x</div>
<div aria-modal="1">x</div>
<div aria-modal="undefined">x</div>
<div aria-modal="null">x</div>
<div aria-modal="a b">x</div>
<div aria-modal>x</div>
<div aria-modal=''>x</div>
<div ARIA-MODAL="nope">x</div>

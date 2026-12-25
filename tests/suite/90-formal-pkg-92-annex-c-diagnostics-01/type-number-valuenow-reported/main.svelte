<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-valuenow="">x</div>
<div aria-valuenow="infinity">x</div>
<div aria-valuenow="NaN">x</div>
<div aria-valuenow="-0x1">x</div>
<div aria-valuenow="1_000">x</div>
<div aria-valuenow="1n">x</div>
<div aria-valuenow="1,5">x</div>
<div aria-valuenow="1 2">x</div>
<div aria-valuenow="٧">x</div>
<div aria-valuenow="abc">x</div>
<div aria-valuenow="true">x</div>
<div aria-valuenow>x</div>
<div aria-valuenow=''>x</div>
<div aria-valuenow=true>x</div>
<div ARIA-VALUENOW="nope">x</div>

<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div tabindex="-1">x</div>
<div tabindex="-0.5">x</div>
<div tabindex="abc">x</div>
<div tabindex="1px">x</div>
<div tabindex="-Infinity">x</div>
<div tabindex="-">x</div>
<div tabindex="&#45;1">x</div>
<div tabindex="null">x</div>
<div tabindex="true">x</div>
<div TABINDEX="0">x</div>

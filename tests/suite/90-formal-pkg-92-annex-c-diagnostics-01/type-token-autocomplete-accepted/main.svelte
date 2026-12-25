<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-autocomplete="none">x</div>
<div aria-autocomplete="None">x</div>
<div aria-autocomplete="both">x</div>
<div aria-autocomplete="inline">x</div>
<div aria-autocomplete="list">x</div>
<div aria-autocomplete={''}>x</div>
<div aria-autocomplete="{x}">x</div>

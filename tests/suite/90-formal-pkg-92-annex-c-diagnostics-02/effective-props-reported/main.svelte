<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<li role="button link" aria-checked="true">x</li>
<li role="none button" aria-checked="true">x</li>
<li role="button none" aria-checked="true">x</li>
<li role="bogus none" aria-checked="true">x</li>
<li role="widget none" aria-checked="true">x</li>
<li role="widget" aria-checked="true">x</li>
<li role="NONE" aria-checked="true">x</li>
<li role="none" aria-checked="true">x</li>
<li role="NOTE" aria-checked="true">x</li>
<li role="Bogus link" aria-checked="true">x</li>
<li role="generic button" aria-checked="true">x</li>
<li role="note button" aria-checked="true">x</li>
<li role="button note" aria-checked="true">x</li>
<li role="presentation note" aria-checked="true">x</li>
<li role="generic" aria-checked="true">x</li>
<li role="window" aria-checked="true">x</li>
<li role="widget note none" aria-checked="true">x</li>
<li role=" note" aria-checked="true">x</li>

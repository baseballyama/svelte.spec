<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<li role="none button" tabindex="0">x</li>
<li role="bogus none" tabindex="0">x</li>
<li role="widget none" tabindex="0">x</li>
<li role="bogus widget" tabindex="0">x</li>
<li role="widget bogus" tabindex="0">x</li>
<li role="widget" tabindex="0">x</li>
<li role=" widget" tabindex="0">x</li>
<li role="WIDGET" tabindex="0">x</li>
<li role="NONE" tabindex="0">x</li>
<li role="none" tabindex="0">x</li>
<li role="NOTE" tabindex="0">x</li>
<li role="bogus" tabindex="0">x</li>
<li role="generic button" tabindex="0">x</li>
<li role="note button" tabindex="0">x</li>
<li role="presentation note" tabindex="0">x</li>
<li role="generic" tabindex="0">x</li>
<li role="window" tabindex="0">x</li>
<li role="widget note none" tabindex="0">x</li>
<li role="" tabindex="0">x</li>
<li role=" " tabindex="0">x</li>
<li role=" note" tabindex="0">x</li>
<li role="link&#xA0;note" tabindex="0">x</li>
<li role="note&#xA0;link" tabindex="0">x</li>
<li role tabindex="0">x</li>
<li role={x} tabindex="0">x</li>
<li role="link {x}" tabindex="0">x</li>
<li ROLE="link" tabindex="0">x</li>
<li tabindex="0">x</li>

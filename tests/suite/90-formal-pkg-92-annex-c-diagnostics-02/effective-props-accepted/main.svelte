<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<li role="switch checkbox" aria-checked="true">x</li>
<li role="bogus widget" aria-checked="true">x</li>
<li role="widget bogus" aria-checked="true">x</li>
<li role=" widget" aria-checked="true">x</li>
<li role="WIDGET" aria-checked="true">x</li>
<li role="bogus" aria-checked="true">x</li>
<li role="" aria-checked="true">x</li>
<li role=" " aria-checked="true">x</li>
<li role="link&#xA0;note" aria-checked="true">x</li>
<li role="note&#xA0;link" aria-checked="true">x</li>
<li role aria-checked="true">x</li>
<li role={x} aria-checked="true">x</li>
<li role="link {x}" aria-checked="true">x</li>
<li ROLE="link" aria-checked="true">x</li>
<li aria-checked="true">x</li>

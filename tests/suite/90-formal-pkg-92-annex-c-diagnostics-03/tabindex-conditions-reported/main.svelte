<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div tabindex="0">x</div>
<li tabindex="0">x</li>
<div tabindex="0" {...rest}>x</div>
<li tabindex="0" {...rest}>x</li>
<div tabindex="0" aria-hidden="true">x</div>
<li tabindex="0" aria-hidden="true">x</li>
<div tabindex="0" aria-hidden>x</div>
<li tabindex="0" aria-hidden>x</li>
<div tabindex="0" aria-hidden={x}>x</div>
<li tabindex="0" aria-hidden={x}>x</li>
<div tabindex="0" aria-hidden="{x}">x</div>
<li tabindex="0" aria-hidden="{x}">x</li>
<div tabindex="0" aria-hidden="false">x</div>
<li tabindex="0" aria-hidden="false">x</li>
<div tabindex="0" aria-hidden="">x</div>
<li tabindex="0" aria-hidden="">x</li>
<div tabindex="0" hidden>x</div>
<li tabindex="0" hidden>x</li>
<div tabindex="0" disabled>x</div>
<li tabindex="0" disabled>x</li>
<div tabindex="0" aria-disabled="true">x</div>
<li tabindex="0" aria-disabled="true">x</li>
<div tabindex="0" contenteditable>x</div>
<li tabindex="0" contenteditable>x</li>
<div tabindex="0" contenteditable="false">x</div>
<li tabindex="0" contenteditable="false">x</li>
<div tabindex="0" contenteditable={x}>x</div>
<li tabindex="0" contenteditable={x}>x</li>
<div tabindex="0" role>x</div>
<li tabindex="0" role>x</li>
<div tabindex="0" role={x}>x</div>
<li tabindex="0" role={x}>x</li>
<div tabindex="0" role="">x</div>
<li tabindex="0" role="">x</li>
<div tabindex="0" role="{x}">x</div>
<li tabindex="0" role="{x}">x</li>
<div tabindex="0" role="link {x}">x</div>
<li tabindex="0" role="link {x}">x</li>
<div tabindex="0" role="Bogus">x</div>
<li tabindex="0" role="Bogus">x</li>
<div tabindex="0" role="none">x</div>
<li tabindex="0" role="none">x</li>
<div tabindex="0" role="bogus none">x</div>
<li tabindex="0" role="bogus none">x</li>
<div tabindex="0" role="article">x</div>
<li tabindex="0" role="article">x</li>
<div tabindex="0" role="generic">x</div>
<li tabindex="0" role="generic">x</li>
<div tabindex="0" role="window">x</div>
<li tabindex="0" role="window">x</li>
<div tabindex="0" {@attach f}>x</div>
<li tabindex="0" {@attach f}>x</li>

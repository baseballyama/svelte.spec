<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="button" onauxclick={f}>x</div>
<div role="button" onbeforeinput={f}>x</div>
<div role="button" oncompositionend={f}>x</div>
<div role="button" oncopy={f}>x</div>
<div role="button" onfocusin={f}>x</div>
<div role="button" onload={f}>x</div>
<div role="button" onlostpointercapture={f}>x</div>
<div role="button" onpaste={f}>x</div>
<div role="button" onpointerrawupdate={f}>x</div>
<div role="button" onselect={f}>x</div>
<div role="button" onsubmit={f}>x</div>
<div role="button" ontoggle={f}>x</div>
<div role="button" onmousewheel={f}>x</div>
<div role="button" onfocus={f}>x</div>
<div role="button" onblur={f}>x</div>
<div role="button" oninput={f}>x</div>
<div role="button" onchange={f}>x</div>
<div role="button" onwheel={f}>x</div>
<div role="button" onscroll={f}>x</div>
<div role="button" ongotpointercapture={f}>x</div>
<div role="button" ontouch={f}>x</div>
<div role="button" onClick={f}>x</div>
<div role="button" onclickcapture={f}>x</div>
<div role="button" ondoubleclick={f}>x</div>
<div role="button" {...rest} onclick={f}>x</div>
<div role="button" {@attach f}>x</div>

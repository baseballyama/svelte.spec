<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="button" onkeypress={f}>x</div>
<div role="button" onkeydown={f}>x</div>
<div role="button" onkeyup={f}>x</div>
<div role="button" onclick={f}>x</div>
<div role="button" oncontextmenu={f}>x</div>
<div role="button" ondblclick={f}>x</div>
<div role="button" ondrag={f}>x</div>
<div role="button" ondragend={f}>x</div>
<div role="button" ondragenter={f}>x</div>
<div role="button" ondragexit={f}>x</div>
<div role="button" ondragleave={f}>x</div>
<div role="button" ondragover={f}>x</div>
<div role="button" ondragstart={f}>x</div>
<div role="button" ondrop={f}>x</div>
<div role="button" onmousedown={f}>x</div>
<div role="button" onmouseenter={f}>x</div>
<div role="button" onmouseleave={f}>x</div>
<div role="button" onmousemove={f}>x</div>
<div role="button" onmouseout={f}>x</div>
<div role="button" onmouseover={f}>x</div>
<div role="button" onmouseup={f}>x</div>
<div role="button" onpointerdown={f}>x</div>
<div role="button" onpointerup={f}>x</div>
<div role="button" onpointermove={f}>x</div>
<div role="button" onpointerenter={f}>x</div>
<div role="button" onpointerleave={f}>x</div>
<div role="button" onpointerover={f}>x</div>
<div role="button" onpointerout={f}>x</div>
<div role="button" onpointercancel={f}>x</div>
<div role="button" ontouchstart={f}>x</div>
<div role="button" ontouchend={f}>x</div>
<div role="button" ontouchmove={f}>x</div>
<div role="button" ontouchcancel={f}>x</div>
<div role="button" onclick="{f}">x</div>
<div role="button" onfocus={f} onclick={f}>x</div>
<div role="button" {@attach f} onclick={f}>x</div>

<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div onclick={f}>x</div>
<p onclick={f}>x</p>
<div onclick={f} aria-hidden="false">x</div>
<p onclick={f} aria-hidden="false">x</p>
<div onclick={f} aria-hidden="">x</div>
<p onclick={f} aria-hidden="">x</p>
<div onclick={f} hidden>x</div>
<p onclick={f} hidden>x</p>
<div onclick={f} disabled>x</div>
<p onclick={f} disabled>x</p>
<div onclick={f} aria-disabled="true">x</div>
<p onclick={f} aria-disabled="true">x</p>
<div onclick={f} contenteditable>x</div>
<p onclick={f} contenteditable>x</p>
<div onclick={f} contenteditable="false">x</div>
<p onclick={f} contenteditable="false">x</p>
<div onclick={f} contenteditable={x}>x</div>
<p onclick={f} contenteditable={x}>x</p>
<div onclick={f} role="">x</div>
<p onclick={f} role="">x</p>
<div onclick={f} role="Bogus">x</div>
<p onclick={f} role="Bogus">x</p>
<div onclick={f} role="link">x</div>
<p onclick={f} role="link">x</p>
<div onclick={f} role="article">x</div>
<p onclick={f} role="article">x</p>
<div onclick={f} role="generic">x</div>
<p onclick={f} role="generic">x</p>
<div onclick={f} role="window">x</div>
<p onclick={f} role="window">x</p>
<div onclick={f} tabindex="0">x</div>
<p onclick={f} tabindex="0">x</p>
<div onclick={f} {@attach f}>x</div>
<p onclick={f} {@attach f}>x</p>

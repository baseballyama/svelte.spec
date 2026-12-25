<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-dropeffect="copy">x</div>
<div aria-dropeffect="COPY">x</div>
<div aria-dropeffect="copy copy">x</div>
<div aria-dropeffect="copy	move">x</div>
<div aria-dropeffect="copy

	move">x</div>
<div aria-dropeffect="copy move">x</div>
<div aria-dropeffect="copy　LINK">x</div>
<div aria-dropeffect="linK">x</div>
<div aria-dropeffect="none execute popup">x</div>
<div aria-dropeffect="execute">x</div>
<div aria-dropeffect="link">x</div>
<div aria-dropeffect="move">x</div>
<div aria-dropeffect="none">x</div>
<div aria-dropeffect="popup">x</div>
<div aria-dropeffect={''}>x</div>
<div aria-dropeffect="{x}">x</div>

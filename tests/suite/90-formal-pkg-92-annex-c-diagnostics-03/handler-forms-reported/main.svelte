<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div onclick="{f}">x</div>
<div onclick='{f}'>x</div>
<div onclick={() => {}}>x</div>
<div onclick={undefined}>x</div>
<div {onclick}>x</div>
<div onfocus={f} onclick={f}>x</div>
<div onclick={f} onscroll={f}>x</div>

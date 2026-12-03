<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h3 contenteditable></h3>
<h3 contenteditable> </h3>
<h3 contenteditable>&nbsp;</h3>
<h3 contenteditable>text</h3>
<h3 contenteditable><img alt="x"></h3>
<h3 contenteditable><img src="s" alt></h3>
<h3 contenteditable><img src="s" title="t"></h3>
<h3 contenteditable><span></span></h3>
<h3 contenteditable><span>x</span></h3>
<h3 contenteditable><span popover>x</span></h3>
<h3 contenteditable><span popover></span></h3>
<h3 contenteditable>{x}</h3>
<h3 contenteditable><!-- c --></h3>
<h3 contenteditable><selectedcontent></selectedcontent></h3>
<h3 contenteditable><svelte:element this={tag}></svelte:element></h3>
<h3 contenteditable><svelte:element this={tag}>x</svelte:element></h3>
<h3 contenteditable>{#if x}a{/if}</h3>
<h3 contenteditable>{@html x}</h3>
<h3 contenteditable><i><b></b></i></h3>
<h3 contenteditable><i><b>x</b></i></h3>

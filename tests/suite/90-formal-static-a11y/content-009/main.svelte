<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h4 title="t"></h4>
<h4 title="t"> </h4>
<h4 title="t">&nbsp;</h4>
<h4 title="t">text</h4>
<h4 title="t"><img alt="x"></h4>
<h4 title="t"><img src="s" alt></h4>
<h4 title="t"><img src="s" title="t"></h4>
<h4 title="t"><span></span></h4>
<h4 title="t"><span>x</span></h4>
<h4 title="t"><span popover>x</span></h4>
<h4 title="t"><span popover></span></h4>
<h4 title="t">{x}</h4>
<h4 title="t"><!-- c --></h4>
<h4 title="t"><selectedcontent></selectedcontent></h4>
<h4 title="t"><svelte:element this={tag}></svelte:element></h4>
<h4 title="t"><svelte:element this={tag}>x</svelte:element></h4>
<h4 title="t">{#if x}a{/if}</h4>
<h4 title="t">{@html x}</h4>
<h4 title="t"><i><b></b></i></h4>
<h4 title="t"><i><b>x</b></i></h4>

<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<a href="/" aria-hidden="true"></a>
<a href="/" aria-hidden="true"> </a>
<a href="/" aria-hidden="true">&nbsp;</a>
<a href="/" aria-hidden="true">text</a>
<a href="/" aria-hidden="true"><img alt="x"></a>
<a href="/" aria-hidden="true"><img src="s" alt></a>
<a href="/" aria-hidden="true"><img src="s" title="t"></a>
<a href="/" aria-hidden="true"><span></span></a>
<a href="/" aria-hidden="true"><span>x</span></a>
<a href="/" aria-hidden="true"><span popover>x</span></a>
<a href="/" aria-hidden="true"><span popover></span></a>
<a href="/" aria-hidden="true">{x}</a>
<a href="/" aria-hidden="true"><!-- c --></a>
<a href="/" aria-hidden="true"><selectedcontent></selectedcontent></a>
<a href="/" aria-hidden="true"><svelte:element this={tag}></svelte:element></a>
<a href="/" aria-hidden="true"><svelte:element this={tag}>x</svelte:element></a>
<a href="/" aria-hidden="true">{#if x}a{/if}</a>
<a href="/" aria-hidden="true">{@html x}</a>
<a href="/" aria-hidden="true"><i><b></b></i></a>
<a href="/" aria-hidden="true"><i><b>x</b></i></a>

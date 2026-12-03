<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<a href="/"></a>
<a href="/"> </a>
<a href="/">&nbsp;</a>
<a href="/">text</a>
<a href="/"><img alt="x"></a>
<a href="/"><img src="s" alt></a>
<a href="/"><img src="s" title="t"></a>
<a href="/"><span></span></a>
<a href="/"><span>x</span></a>
<a href="/"><span popover>x</span></a>
<a href="/"><span popover></span></a>
<a href="/">{x}</a>
<a href="/"><!-- c --></a>
<a href="/"><selectedcontent></selectedcontent></a>
<a href="/"><svelte:element this={tag}></svelte:element></a>
<a href="/"><svelte:element this={tag}>x</svelte:element></a>
<a href="/">{#if x}a{/if}</a>
<a href="/">{@html x}</a>
<a href="/"><i><b></b></i></a>
<a href="/"><i><b>x</b></i></a>

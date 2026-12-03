<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h1></h1>
<h1> </h1>
<h1>&nbsp;</h1>
<h1>text</h1>
<h1><img alt="x"></h1>
<h1><img src="s" alt></h1>
<h1><img src="s" title="t"></h1>
<h1><span></span></h1>
<h1><span>x</span></h1>
<h1><span popover>x</span></h1>
<h1><span popover></span></h1>
<h1>{x}</h1>
<h1><!-- c --></h1>
<h1><selectedcontent></selectedcontent></h1>
<h1><svelte:element this={tag}></svelte:element></h1>
<h1><svelte:element this={tag}>x</svelte:element></h1>
<h1>{#if x}a{/if}</h1>
<h1>{@html x}</h1>
<h1><i><b></b></i></h1>
<h1><i><b>x</b></i></h1>

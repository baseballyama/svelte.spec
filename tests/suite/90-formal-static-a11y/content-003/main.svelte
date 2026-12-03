<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h6></h6>
<h6> </h6>
<h6>&nbsp;</h6>
<h6>text</h6>
<h6><img alt="x"></h6>
<h6><img src="s" alt></h6>
<h6><img src="s" title="t"></h6>
<h6><span></span></h6>
<h6><span>x</span></h6>
<h6><span popover>x</span></h6>
<h6><span popover></span></h6>
<h6>{x}</h6>
<h6><!-- c --></h6>
<h6><selectedcontent></selectedcontent></h6>
<h6><svelte:element this={tag}></svelte:element></h6>
<h6><svelte:element this={tag}>x</svelte:element></h6>
<h6>{#if x}a{/if}</h6>
<h6>{@html x}</h6>
<h6><i><b></b></i></h6>
<h6><i><b>x</b></i></h6>

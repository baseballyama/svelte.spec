<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h2 contenteditable bind:innerHTML={v}></h2>
<h2 contenteditable bind:innerHTML={v}> </h2>
<h2 contenteditable bind:innerHTML={v}>&nbsp;</h2>
<h2 contenteditable bind:innerHTML={v}>text</h2>
<h2 contenteditable bind:innerHTML={v}><img alt="x"></h2>
<h2 contenteditable bind:innerHTML={v}><img src="s" alt></h2>
<h2 contenteditable bind:innerHTML={v}><img src="s" title="t"></h2>
<h2 contenteditable bind:innerHTML={v}><span></span></h2>
<h2 contenteditable bind:innerHTML={v}><span>x</span></h2>
<h2 contenteditable bind:innerHTML={v}><span popover>x</span></h2>
<h2 contenteditable bind:innerHTML={v}><span popover></span></h2>
<h2 contenteditable bind:innerHTML={v}>{x}</h2>
<h2 contenteditable bind:innerHTML={v}><!-- c --></h2>
<h2 contenteditable bind:innerHTML={v}><selectedcontent></selectedcontent></h2>
<h2 contenteditable bind:innerHTML={v}><svelte:element this={tag}></svelte:element></h2>
<h2 contenteditable bind:innerHTML={v}><svelte:element this={tag}>x</svelte:element></h2>
<h2 contenteditable bind:innerHTML={v}>{#if x}a{/if}</h2>
<h2 contenteditable bind:innerHTML={v}>{@html x}</h2>
<h2 contenteditable bind:innerHTML={v}><i><b></b></i></h2>
<h2 contenteditable bind:innerHTML={v}><i><b>x</b></i></h2>

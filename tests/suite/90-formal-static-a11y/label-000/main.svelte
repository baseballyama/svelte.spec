<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<label></label>
<label>text</label>
<label><input></label>
<label><span><input></span></label>
<label>{#if x}<select></select>{/if}</label>
<label><svelte:element this={tag}></svelte:element></label>
<label>{@render x()}</label>
<label><keygen></label>
<label><meter></meter></label>
<label><output></output></label>
<label><progress></progress></label>
<label><textarea></textarea></label>
<label><button>b</button></label>
<label><img alt="a"></label>
<label>{@html x}</label>
<label><my-element></my-element></label>
<label>{#snippet s()}<input>{/snippet}</label>
<label><BUTTON>b</BUTTON></label>
<label for="i"></label>
<label {...x}></label>

<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<label><button title="t"></button></label>
<label><meter></meter></label>
<label><output></output></label>
<label><progress></progress></label>
<label><select></select></label>
<label><textarea></textarea></label>
<label><svelte:element this={tag}></svelte:element></label>
<label><svelte:element this={'b'}></svelte:element></label>
<label><x.Input></x.Input></label>
<label>{@render x()}</label>
<label>{@render x?.()}</label>
<label><input></label>
<label><keygen></label>
<label><input type="hidden"></label>
<label><Comp></Comp></label>
<label><template><input></template></label>
<label><Input></Input></label>
<label><INPUT></INPUT></label>

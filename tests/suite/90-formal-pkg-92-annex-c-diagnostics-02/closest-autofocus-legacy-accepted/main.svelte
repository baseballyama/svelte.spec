<script>
	let x, tag, Child;
	function f() {}
</script>

<dialog><slot><input AutoFocus={x}></slot></dialog>
<dialog><svelte:component this={Child}><input AutoFocus={x}></svelte:component></dialog>
<dialog><slot shadowrootmode="open"><slot><input AutoFocus={x}></slot></slot></dialog>
<dialog><slot><slot name="b"><input AutoFocus={x}></slot></slot></dialog>
<dialog><svelte:element this={tag} shadowrootmode="open"><slot><input AutoFocus={x}></slot></svelte:element></dialog>

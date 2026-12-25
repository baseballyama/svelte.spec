<script>
	let x, tag, Child;
	function f() {}
</script>

<div><slot><input AutoFocus={x}></slot></div>
<dialog><div><slot><input AutoFocus={x}></slot></div></dialog>
<slot><input AutoFocus={x}></slot>
<Child><svelte:fragment slot="a"><input AutoFocus={x}></svelte:fragment></Child>
<dialog><template shadowrootmode="open"><slot><slot><input AutoFocus={x}></slot></slot></template></dialog>

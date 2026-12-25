<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<dialog autofocus>x</dialog>
<dialog autofocus={x}>x</dialog>
<dialog autofocus="false">x</dialog>
<dialog AUTOFOCUS>x</dialog>
<Child autofocus>x</Child>
<input auto-focus>
<dialog><dialog autofocus>x</dialog></dialog>
<div><dialog autofocus>x</dialog></div>

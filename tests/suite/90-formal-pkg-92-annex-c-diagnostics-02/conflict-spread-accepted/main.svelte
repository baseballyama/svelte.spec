<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<input role="note" {...rest}>
<input {...x} role="note">
<button role="note" {...rest}>x</button>
<button {...x} role="note">x</button>
<td role="note" {...rest}>x</td>
<td {...x} role="note">x</td>
<li role="link" {...rest}>x</li>
<li {...x} role="link">x</li>
<h1 role="link" {...rest}>x</h1>
<h1 {...x} role="link">x</h1>
<form role="link" {...rest}>x</form>
<form {...x} role="link">x</form>

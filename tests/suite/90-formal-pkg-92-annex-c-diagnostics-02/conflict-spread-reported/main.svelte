<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<input role="note">
<input {@attach f} role="note">
<button role="note">x</button>
<button {@attach f} role="note">x</button>
<td role="note">x</td>
<td {@attach f} role="note">x</td>
<li role="link">x</li>
<li {@attach f} role="link">x</li>
<h1 role="link">x</h1>
<h1 {@attach f} role="link">x</h1>
<form role="link">x</form>
<form {@attach f} role="link">x</form>

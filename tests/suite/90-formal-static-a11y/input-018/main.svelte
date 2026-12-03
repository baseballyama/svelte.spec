<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type={x}>
<input type={x} list="l">
<input type={x} role="button">
<input type={x} role="textbox">
<input type={x} role="combobox" list="l">
<input type={x} role="searchbox">
<input type={x} role="checkbox">
<input type={x} role="slider">
<input type={x} alt="a">
<input type={x} aria-label="a">
<input type={x} autocomplete="on">
<input type={x} autocomplete="nope">
<input type={x} onclick={f}>
<input type={x} aria-checked="true">
<menuitem type={x}>x</menuitem>
<menuitem type={x} role="menuitem">x</menuitem>
<menuitem type={x} role="menuitemcheckbox">x</menuitem>

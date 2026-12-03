<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="reset">
<input type="reset" list="l">
<input type="reset" role="button">
<input type="reset" role="textbox">
<input type="reset" role="combobox" list="l">
<input type="reset" role="searchbox">
<input type="reset" role="checkbox">
<input type="reset" role="slider">
<input type="reset" alt="a">
<input type="reset" aria-label="a">
<input type="reset" autocomplete="on">
<input type="reset" autocomplete="nope">
<input type="reset" onclick={f}>
<input type="reset" aria-checked="true">
<menuitem type="reset">x</menuitem>
<menuitem type="reset" role="menuitem">x</menuitem>
<menuitem type="reset" role="menuitemcheckbox">x</menuitem>

<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="BUTTON">
<input type="BUTTON" list="l">
<input type="BUTTON" role="button">
<input type="BUTTON" role="textbox">
<input type="BUTTON" role="combobox" list="l">
<input type="BUTTON" role="searchbox">
<input type="BUTTON" role="checkbox">
<input type="BUTTON" role="slider">
<input type="BUTTON" alt="a">
<input type="BUTTON" aria-label="a">
<input type="BUTTON" autocomplete="on">
<input type="BUTTON" autocomplete="nope">
<input type="BUTTON" onclick={f}>
<input type="BUTTON" aria-checked="true">
<menuitem type="BUTTON">x</menuitem>
<menuitem type="BUTTON" role="menuitem">x</menuitem>
<menuitem type="BUTTON" role="menuitemcheckbox">x</menuitem>

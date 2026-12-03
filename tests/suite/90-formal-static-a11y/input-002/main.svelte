<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="button">
<input type="button" list="l">
<input type="button" role="button">
<input type="button" role="textbox">
<input type="button" role="combobox" list="l">
<input type="button" role="searchbox">
<input type="button" role="checkbox">
<input type="button" role="slider">
<input type="button" alt="a">
<input type="button" aria-label="a">
<input type="button" autocomplete="on">
<input type="button" autocomplete="nope">
<input type="button" onclick={f}>
<input type="button" aria-checked="true">
<menuitem type="button">x</menuitem>
<menuitem type="button" role="menuitem">x</menuitem>
<menuitem type="button" role="menuitemcheckbox">x</menuitem>

<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="text">
<input type="text" list="l">
<input type="text" role="button">
<input type="text" role="textbox">
<input type="text" role="combobox" list="l">
<input type="text" role="searchbox">
<input type="text" role="checkbox">
<input type="text" role="slider">
<input type="text" alt="a">
<input type="text" aria-label="a">
<input type="text" autocomplete="on">
<input type="text" autocomplete="nope">
<input type="text" onclick={f}>
<input type="text" aria-checked="true">
<menuitem type="text">x</menuitem>
<menuitem type="text" role="menuitem">x</menuitem>
<menuitem type="text" role="menuitemcheckbox">x</menuitem>

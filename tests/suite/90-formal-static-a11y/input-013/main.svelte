<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="url">
<input type="url" list="l">
<input type="url" role="button">
<input type="url" role="textbox">
<input type="url" role="combobox" list="l">
<input type="url" role="searchbox">
<input type="url" role="checkbox">
<input type="url" role="slider">
<input type="url" alt="a">
<input type="url" aria-label="a">
<input type="url" autocomplete="on">
<input type="url" autocomplete="nope">
<input type="url" onclick={f}>
<input type="url" aria-checked="true">
<menuitem type="url">x</menuitem>
<menuitem type="url" role="menuitem">x</menuitem>
<menuitem type="url" role="menuitemcheckbox">x</menuitem>

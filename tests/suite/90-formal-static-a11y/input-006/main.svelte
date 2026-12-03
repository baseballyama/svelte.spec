<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="checkbox">
<input type="checkbox" list="l">
<input type="checkbox" role="button">
<input type="checkbox" role="textbox">
<input type="checkbox" role="combobox" list="l">
<input type="checkbox" role="searchbox">
<input type="checkbox" role="checkbox">
<input type="checkbox" role="slider">
<input type="checkbox" alt="a">
<input type="checkbox" aria-label="a">
<input type="checkbox" autocomplete="on">
<input type="checkbox" autocomplete="nope">
<input type="checkbox" onclick={f}>
<input type="checkbox" aria-checked="true">
<menuitem type="checkbox">x</menuitem>
<menuitem type="checkbox" role="menuitem">x</menuitem>
<menuitem type="checkbox" role="menuitemcheckbox">x</menuitem>

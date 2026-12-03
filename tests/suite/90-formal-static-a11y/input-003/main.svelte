<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="image">
<input type="image" list="l">
<input type="image" role="button">
<input type="image" role="textbox">
<input type="image" role="combobox" list="l">
<input type="image" role="searchbox">
<input type="image" role="checkbox">
<input type="image" role="slider">
<input type="image" alt="a">
<input type="image" aria-label="a">
<input type="image" autocomplete="on">
<input type="image" autocomplete="nope">
<input type="image" onclick={f}>
<input type="image" aria-checked="true">
<menuitem type="image">x</menuitem>
<menuitem type="image" role="menuitem">x</menuitem>
<menuitem type="image" role="menuitemcheckbox">x</menuitem>

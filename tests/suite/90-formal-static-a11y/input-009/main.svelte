<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="number">
<input type="number" list="l">
<input type="number" role="button">
<input type="number" role="textbox">
<input type="number" role="combobox" list="l">
<input type="number" role="searchbox">
<input type="number" role="checkbox">
<input type="number" role="slider">
<input type="number" alt="a">
<input type="number" aria-label="a">
<input type="number" autocomplete="on">
<input type="number" autocomplete="nope">
<input type="number" onclick={f}>
<input type="number" aria-checked="true">
<menuitem type="number">x</menuitem>
<menuitem type="number" role="menuitem">x</menuitem>
<menuitem type="number" role="menuitemcheckbox">x</menuitem>

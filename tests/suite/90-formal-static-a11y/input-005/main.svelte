<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="submit">
<input type="submit" list="l">
<input type="submit" role="button">
<input type="submit" role="textbox">
<input type="submit" role="combobox" list="l">
<input type="submit" role="searchbox">
<input type="submit" role="checkbox">
<input type="submit" role="slider">
<input type="submit" alt="a">
<input type="submit" aria-label="a">
<input type="submit" autocomplete="on">
<input type="submit" autocomplete="nope">
<input type="submit" onclick={f}>
<input type="submit" aria-checked="true">
<menuitem type="submit">x</menuitem>
<menuitem type="submit" role="menuitem">x</menuitem>
<menuitem type="submit" role="menuitemcheckbox">x</menuitem>

<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="tel">
<input type="tel" list="l">
<input type="tel" role="button">
<input type="tel" role="textbox">
<input type="tel" role="combobox" list="l">
<input type="tel" role="searchbox">
<input type="tel" role="checkbox">
<input type="tel" role="slider">
<input type="tel" alt="a">
<input type="tel" aria-label="a">
<input type="tel" autocomplete="on">
<input type="tel" autocomplete="nope">
<input type="tel" onclick={f}>
<input type="tel" aria-checked="true">
<menuitem type="tel">x</menuitem>
<menuitem type="tel" role="menuitem">x</menuitem>
<menuitem type="tel" role="menuitemcheckbox">x</menuitem>

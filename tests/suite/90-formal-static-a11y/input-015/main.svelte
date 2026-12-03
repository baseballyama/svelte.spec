<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="hidden">
<input type="hidden" list="l">
<input type="hidden" role="button">
<input type="hidden" role="textbox">
<input type="hidden" role="combobox" list="l">
<input type="hidden" role="searchbox">
<input type="hidden" role="checkbox">
<input type="hidden" role="slider">
<input type="hidden" alt="a">
<input type="hidden" aria-label="a">
<input type="hidden" autocomplete="on">
<input type="hidden" autocomplete="nope">
<input type="hidden" onclick={f}>
<input type="hidden" aria-checked="true">
<menuitem type="hidden">x</menuitem>
<menuitem type="hidden" role="menuitem">x</menuitem>
<menuitem type="hidden" role="menuitemcheckbox">x</menuitem>

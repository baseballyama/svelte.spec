<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="radio">
<input type="radio" list="l">
<input type="radio" role="button">
<input type="radio" role="textbox">
<input type="radio" role="combobox" list="l">
<input type="radio" role="searchbox">
<input type="radio" role="checkbox">
<input type="radio" role="slider">
<input type="radio" alt="a">
<input type="radio" aria-label="a">
<input type="radio" autocomplete="on">
<input type="radio" autocomplete="nope">
<input type="radio" onclick={f}>
<input type="radio" aria-checked="true">
<menuitem type="radio">x</menuitem>
<menuitem type="radio" role="menuitem">x</menuitem>
<menuitem type="radio" role="menuitemcheckbox">x</menuitem>

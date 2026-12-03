<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input>
<input list="l">
<input role="button">
<input role="textbox">
<input role="combobox" list="l">
<input role="searchbox">
<input role="checkbox">
<input role="slider">
<input alt="a">
<input aria-label="a">
<input autocomplete="on">
<input autocomplete="nope">
<input onclick={f}>
<input aria-checked="true">
<menuitem>x</menuitem>
<menuitem role="menuitem">x</menuitem>
<menuitem role="menuitemcheckbox">x</menuitem>

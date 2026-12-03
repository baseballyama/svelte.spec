<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="date">
<input type="date" list="l">
<input type="date" role="button">
<input type="date" role="textbox">
<input type="date" role="combobox" list="l">
<input type="date" role="searchbox">
<input type="date" role="checkbox">
<input type="date" role="slider">
<input type="date" alt="a">
<input type="date" aria-label="a">
<input type="date" autocomplete="on">
<input type="date" autocomplete="nope">
<input type="date" onclick={f}>
<input type="date" aria-checked="true">
<menuitem type="date">x</menuitem>
<menuitem type="date" role="menuitem">x</menuitem>
<menuitem type="date" role="menuitemcheckbox">x</menuitem>

<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="search">
<input type="search" list="l">
<input type="search" role="button">
<input type="search" role="textbox">
<input type="search" role="combobox" list="l">
<input type="search" role="searchbox">
<input type="search" role="checkbox">
<input type="search" role="slider">
<input type="search" alt="a">
<input type="search" aria-label="a">
<input type="search" autocomplete="on">
<input type="search" autocomplete="nope">
<input type="search" onclick={f}>
<input type="search" aria-checked="true">
<menuitem type="search">x</menuitem>
<menuitem type="search" role="menuitem">x</menuitem>
<menuitem type="search" role="menuitemcheckbox">x</menuitem>

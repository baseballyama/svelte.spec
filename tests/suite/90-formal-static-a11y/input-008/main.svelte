<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="range">
<input type="range" list="l">
<input type="range" role="button">
<input type="range" role="textbox">
<input type="range" role="combobox" list="l">
<input type="range" role="searchbox">
<input type="range" role="checkbox">
<input type="range" role="slider">
<input type="range" alt="a">
<input type="range" aria-label="a">
<input type="range" autocomplete="on">
<input type="range" autocomplete="nope">
<input type="range" onclick={f}>
<input type="range" aria-checked="true">
<menuitem type="range">x</menuitem>
<menuitem type="range" role="menuitem">x</menuitem>
<menuitem type="range" role="menuitemcheckbox">x</menuitem>

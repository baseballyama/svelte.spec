<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input type="email">
<input type="email" list="l">
<input type="email" role="button">
<input type="email" role="textbox">
<input type="email" role="combobox" list="l">
<input type="email" role="searchbox">
<input type="email" role="checkbox">
<input type="email" role="slider">
<input type="email" alt="a">
<input type="email" aria-label="a">
<input type="email" autocomplete="on">
<input type="email" autocomplete="nope">
<input type="email" onclick={f}>
<input type="email" aria-checked="true">
<menuitem type="email">x</menuitem>
<menuitem type="email" role="menuitem">x</menuitem>
<menuitem type="email" role="menuitemcheckbox">x</menuitem>

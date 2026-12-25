<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<select role="combobox listbox">x</select>
<h1 role="heading">x</h1>
<h2 role="heading">x</h2>
<h3 role="heading">x</h3>
<h4 role="heading">x</h4>
<h5 role="heading">x</h5>
<h6 role="heading">x</h6>
<input type="checkbox" role="checkbox switch">
<input type="radio" role="radio">
<input type="range" role="slider">
<option role="option">x</option>
<svelte:element this={tag} type="checkbox" role="checkbox">x</svelte:element>

<svelte:options customRenderer="./renderer.js" />
<script>let v = $state('b');</script>
<select value={v}>
	<button><selectedcontent></selectedcontent></button>
	<option value="a"><span>Rich</span> A</option>
	<option value="b">B</option>
</select>
<table><tr><td>cell</td></tr></table>
<svg><circle r="1"></circle></svg>
<input type="checkbox" />

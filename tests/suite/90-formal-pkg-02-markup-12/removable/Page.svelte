<script>
	let { on } = $props();
</script><select> <option>a</option> <option>b</option>
</select><datalist><option>c</option> 
<option>d</option></datalist><table><colgroup><col> <col></colgroup> <thead><tr><th>h</th>
<th>i</th></tr> <tr></tr></thead>
<tbody><tr><td>1</td> <td>2</td>
{#if on}<td>3</td>
<td>4</td>{/if}</tr> <tr></tr></tbody> <tfoot><tr></tr> <tr></tr></tfoot></table><ul><li>x</li> <li>y</li></ul><svg><g></g> <g><rect></rect>
<rect></rect></g>
{#if on}<g></g> <g></g>{/if}</svg>
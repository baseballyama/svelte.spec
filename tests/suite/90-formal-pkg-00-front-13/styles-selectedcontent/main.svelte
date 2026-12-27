<select>
	<button><selectedcontent></selectedcontent></button>
	<option value="a"><b>A</b></option>
</select>
<option value="c"><i>C</i></option>

<style>
	selectedcontent b, button b { top: 0 }
	selectedcontent i, button i { top: 1px }
	option > b, option > i { top: 2px }
</style>

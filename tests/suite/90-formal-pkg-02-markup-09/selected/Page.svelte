<script>
	let { v, w } = $props();
</script>

<select multiple><option selected={v}>a</option><option selected="{w}">b</option><option selected>c</option></select>
<select><optgroup label="g"><option SELECTED={w}>d</option></optgroup></select>

<script>
	let v = $state('a&b');
</script>

<select value={v}><option value="a&b">1</option><option value="c">2</option></select>
<select value="a&b"><option value={v}>1</option><option value="c">2</option></select>
<select value={v}><option>a&b</option><option>c</option></select>

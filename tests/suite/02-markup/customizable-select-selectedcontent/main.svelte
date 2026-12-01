<script>
	let value = $state('a');
</script>

<button onclick={() => (value = 'b')}>go</button>
<select {value}><button><selectedcontent></selectedcontent></button><option>a</option><option>b</option></select>

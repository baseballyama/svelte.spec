<script>
	let d = $state('b');
</script>

<button onclick={() => (d = 'c')}>go</button>
<select defaultValue={d}><option>a</option><option>b</option><option>c</option></select>
<select multiple defaultValue={['a', 'c']}><option>a</option><option>b</option><option>c</option></select>

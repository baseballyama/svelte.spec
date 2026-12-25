<script>
	let v = $state('a');
	let w = $state(5);
</script>

<select bind:value={v} bind:clientWidth={w} bind:focused={w}><option>a</option></select>

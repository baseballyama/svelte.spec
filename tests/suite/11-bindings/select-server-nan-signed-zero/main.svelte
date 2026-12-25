<script>
	let nan = $state(NaN);
	let zero = $state(-0);
	let several = $state([NaN, -0]);
</script>

<select bind:value={nan}><option value={NaN}>a</option><option value={1}>b</option></select>
<select bind:value={zero}><option value={0}>a</option><option value={1}>b</option></select>
<select multiple bind:value={several}><option value={NaN}>a</option><option value={0}>b</option><option value={1}>c</option></select>

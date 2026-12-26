<script>
	let first = $state();
	let enabled = $state();
</script>

<select bind:value={first}>{#if true}<option value="a">A</option>{/if}<option value="b">B</option></select>
<select bind:value={enabled}><option value="c" disabled>C</option><option value="d">D</option></select>
<output>{first}</output><output>{enabled}</output>

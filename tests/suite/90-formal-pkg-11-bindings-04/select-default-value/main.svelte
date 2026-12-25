<script>
	let one = $state(1);
	let nul = $state(null);
	let nan = $state(NaN);
	let zero = $state(0);
	let u = $state(undefined);
	let a = $state('a');
	let ds = $state(['a', 0]);
</script>

<select bind:value={u} defaultValue={one}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select defaultValue="a" bind:value={u}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select defaultValue={one} bind:value={a}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select defaultValue={one} bind:value={nul}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select multiple bind:value={u} defaultValue={ds}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>

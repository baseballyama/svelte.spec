<script>
	let one = $state(1);
	let nul = $state(null);
	let nan = $state(NaN);
	let zero = $state(0);
	let v0 = $state('a');
	let v1 = $state(1);
	let v2 = $state('1');
	let v3 = $state(null);
	let v4 = $state(NaN);
	let v5 = $state(-0);
	let v6 = $state(undefined);
	let v7 = $state('none');
</script>

<select id="s0" bind:value={v0}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select id="s1" bind:value={v1}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select id="s2" bind:value={v2}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select id="s3" bind:value={v3}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select id="s4" bind:value={v4}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select id="s5" bind:value={v5}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select id="s6" bind:value={v6}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select id="s7" bind:value={v7}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>

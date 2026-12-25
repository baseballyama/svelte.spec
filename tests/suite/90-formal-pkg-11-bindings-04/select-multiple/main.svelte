<script>
	let one = $state(1);
	let nul = $state(null);
	let nan = $state(NaN);
	let zero = $state(0);
	let v0 = $state(['a', 1]);
	let v1 = $state(['1', null]);
	let v2 = $state([NaN]);
	let v3 = $state([-0]);
	let v4 = $state([]);
	let v5 = $state('a');
	let v6 = $state(undefined);
</script>

<select multiple bind:value={v0}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select multiple="" bind:value={v1}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select multiple bind:value={v2}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select multiple="" bind:value={v3}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select multiple bind:value={v4}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select multiple="" bind:value={v5}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>
<select multiple bind:value={v6}><option value="a">A</option><option value={one}>One</option><option>{one}</option><option>a</option><option value={nul}>null</option><option value={nan}>NaN</option><option value={zero}>zero</option></select>

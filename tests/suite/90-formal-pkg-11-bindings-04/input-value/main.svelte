<script>
	let v0 = $state('a"b<i>&amp;');
	let v1 = $state('');
	let v2 = $state('x');
	let v3 = $state(0);
	let v4 = $state(7);
	let v5 = $state(-0);
	let v6 = $state(NaN);
	let v7 = $state(false);
	let v8 = $state(true);
	let v9 = $state(null);
	let v10 = $state(undefined);
	let v11 = $state([1, 'b']);
	let ty = $state('file');
</script>

<input id="i0" bind:value={v0} />
<input type="number" id="i1" bind:value={v1} />
<input type="text" id="i2" bind:value={v2} />
<input id="i3" bind:value={v3} />
<input type="text" id="i4" bind:value={v4} />
<input type="number" id="i5" bind:value={v5} />
<input id="i6" bind:value={v6} />
<input type="number" id="i7" bind:value={v7} />
<input type="text" id="i8" bind:value={v8} />
<input id="i9" bind:value={v9} />
<input type="text" id="i10" bind:value={v10} />
<input type="number" id="i11" bind:value={v11} />
<input bind:value={v2} type={ty} />

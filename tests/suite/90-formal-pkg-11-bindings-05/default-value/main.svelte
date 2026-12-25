<script>
	let v0 = $state.raw(undefined);
	let v1 = $state.raw(null);
	let v2 = $state.raw(undefined);
	let v3 = $state.raw(null);
	let v4 = $state.raw("v");
	let v5 = $state.raw("");
	let v6 = $state.raw(undefined);
	let v7 = $state.raw(null);
	let v8 = $state.raw("w");
	let v9 = $state.raw("");
	let v10 = $state.raw(undefined);
	let v11 = $state.raw(0);

	export const get = () => [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
		if (i === 5) v5 = v;
		if (i === 6) v6 = v;
		if (i === 7) v7 = v;
		if (i === 8) v8 = v;
		if (i === 9) v9 = v;
		if (i === 10) v10 = v;
		if (i === 11) v11 = v;
	}
</script>

<input class="e" type="text" defaultValue="7" bind:value={v0} />
<input class="e" type="number" defaultValue="7" bind:value={v1} />
<input class="e" type="range" bind:value={v2} />
<input class="e" type="number" defaultValue="abc" bind:value={v3} />
<input class="e" type="text" defaultValue="7" bind:value={v4} />
<input class="e" type="text" defaultValue="7" bind:value={v5} />
<textarea class="e" bind:value={v6}>one
 two</textarea>
<textarea class="e" bind:value={v7}>3</textarea>
<textarea class="e" bind:value={v8}>child</textarea>
<textarea class="e" bind:value={v9}>child</textarea>
<textarea class="e" bind:value={v10}></textarea>
<input class="e" type="number" defaultValue="7" bind:value={v11} />

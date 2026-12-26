<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw("b");
	let v2 = $state.raw(1);
	let v3 = $state.raw(2);
	let v4 = $state.raw("t");
	let v5 = $state.raw(false);
	let v6 = $state.raw(true);
	let v7 = $state.raw("b");
	let v8 = $state.raw(["b"]);
	let v9 = $state.raw("z");
	let v10 = $state.raw("a");

	export const get = () => [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10];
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
	}
</script>

<form>
	<input class="e" type="text" defaultValue="d" bind:value={v0} />
	<input class="e" type="text" bind:value={v1} />
	<input class="e" type="number" defaultValue="7" bind:value={v2} />
	<input class="e" type="number" bind:value={v3} />
	<textarea class="e" bind:value={v4}>child</textarea>
	<input class="e" type="checkbox" defaultChecked={true} bind:checked={v5} />
	<input class="e" type="checkbox" bind:checked={v6} />
	<input class="e" type="radio" name="r" value="a" defaultChecked={true} bind:group={v7} />
	<input class="e" type="radio" name="r" value="b" bind:group={v7} />
	<input class="e" type="checkbox" value="a" defaultChecked={true} bind:group={v8} />
	<input class="e" type="checkbox" value="b" bind:group={v8} />
	<select class="e" bind:value={v10}>
		<option value="b">t</option>
		<option value="a">t</option>
	</select>
</form>
<form>
	<input class="e" type="text" defaultValue="other" bind:value={v9} />
</form>

<script>
	import User from './User.svelte';
	let v0 = $state.raw("a");
	let v1 = $state.raw(5);
	let v2 = $state.raw(30);
	let v3 = $state.raw("2020-01-01");
	let v4 = $state.raw("long");
	let v5 = $state.raw(false);
	let v6 = $state.raw(true);
	let v7 = $state.raw("same");
	let v8 = $state.raw(6);
	let v9 = $state.raw(true);
	let v10 = $state.raw(undefined);
	let v11 = $state.raw("d");
	let v12 = $state.raw("c");

	export const get = () => [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12];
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
		if (i === 12) v12 = v;
	}
</script>

<User />
<input class="e" type="text" bind:value={v0} />
<input class="e" type="number" bind:value={v1} />
<input class="e" type="range" bind:value={v2} />
<input class="e" type="date" bind:value={v3} />
<textarea class="e" bind:value={v4}>child</textarea>
<input class="e" type="checkbox" bind:checked={v5} />
<input class="e" type="checkbox" bind:checked={v6} />
<input class="e" type="text" bind:value={v7} />
<input class="e" type="number" bind:value={v8} />
<input class="e" type="checkbox" bind:checked={v9} />
<input class="e" type="text" bind:value={v10} />
<textarea class="e" bind:value={v12}>child</textarea>

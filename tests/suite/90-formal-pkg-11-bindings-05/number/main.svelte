<script>
	let v0 = $state.raw(5);
	let v1 = $state.raw(7);
	let v2 = $state.raw("a");

	export const get = () => [v0, v1, v2];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<input class="e" type="number" bind:value={v0} />
<input class="e" type="range" bind:value={v1} />
<input class="e" type="text" bind:value={v2} />

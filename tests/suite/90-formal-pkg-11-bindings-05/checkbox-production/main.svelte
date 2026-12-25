<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw("h");

	export const get = () => [v0, v1];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<input class="e" type="checkbox" bind:value={v0} />
<input class="e" type="hidden" bind:value={v1} />

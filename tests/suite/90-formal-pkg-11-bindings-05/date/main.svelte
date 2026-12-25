<script>
	let v0 = $state.raw("2020-01-01");

	export const get = () => [v0];
	export function set(i, v) {
		if (i === 0) v0 = v;
	}
</script>

<input class="e" type="date" bind:value={v0} />

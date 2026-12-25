<script>
	let v0 = $state.raw("a");

	export const get = () => [v0];
	export function set(i, v) {
		if (i === 0) v0 = v;
	}
</script>

<input class="e" type="checkbox" bind:value={v0} />

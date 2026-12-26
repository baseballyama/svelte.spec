<script>
	let v0 = $state.raw(undefined);

	export const get = () => [v0];
	export function set(i, v) {
		if (i === 0) v0 = v;
	}
</script>

<form>
	<input class="e" type="file" bind:files={v0} />
</form>

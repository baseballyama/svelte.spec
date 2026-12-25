<script>
	let v0 = $state.raw(undefined);
	let v1 = $state.raw(null);

	export const get = () => [v0, v1];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<textarea class="e" bind:value={v0}>child</textarea>
<textarea class="e" bind:value={v1}>3</textarea>

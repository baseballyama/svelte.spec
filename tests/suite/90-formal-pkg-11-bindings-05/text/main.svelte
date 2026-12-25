<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw("b");

	export const get = () => [v0, v1];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<input class="e" type="text" bind:value={v0} />
<textarea class="e" bind:value={v0}>child</textarea>
<input class="e" type="search" defaultValue="dflt" bind:value={v1} />
<textarea class="e" bind:value={v1}></textarea>

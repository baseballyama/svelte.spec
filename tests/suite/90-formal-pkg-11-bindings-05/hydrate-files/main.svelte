<script>
	import User from './User.svelte';
	let v0 = $state.raw(undefined);
	let v1 = $state.raw(null);

	export const get = () => [v0, v1];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<User />
<input class="e" type="file" bind:files={v0} />
<input class="e" type="file" bind:files={v1} />

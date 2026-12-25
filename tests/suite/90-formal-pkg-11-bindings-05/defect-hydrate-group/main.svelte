<script>
	import User from './User.svelte';
	let v0 = $state.raw(["a"]);
	let v1 = $state.raw(["b", undefined]);

	export const get = () => [v0, v1];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<User />
<input class="e" type="checkbox" value="a" bind:group={v0} />
<input class="e" type="checkbox" value="a" bind:group={v0} />
<input class="e" type="checkbox" value="b" bind:group={v1} />
<input class="e" type="checkbox" bind:group={v1} />

<script>
	import User from './User.svelte';
	let v0 = $state.raw(["a", 2]);
	let v1 = $state.raw("a");
	let v2 = $state.raw("b");
	let v3 = $state.raw(["a"]);
	let v4 = $state.raw("b");
	let v5 = $state.raw("c");
	let v6 = $state.raw([undefined]);
	let v7 = $state.raw("");

	export const get = () => [v0, v1, v2, v3, v4, v5, v6, v7];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
		if (i === 5) v5 = v;
		if (i === 6) v6 = v;
		if (i === 7) v7 = v;
	}
</script>

<User />
<input class="e" type="checkbox" value="a" bind:group={v0} />
<input class="e" type="checkbox" value="b" bind:group={v0} />
<input class="e" type="checkbox" value={2} bind:group={v0} />
<input class="e" type="radio" name="r" value="a" bind:group={v1} />
<input class="e" type="radio" name="r" value="b" bind:group={v1} />
<input class="e" type="radio" name="r" value="c" bind:group={v1} />
<input class="e" type="radio" value="a" bind:group={v2} />
<input class="e" type="radio" value="b" bind:group={v2} />
<input class="e" type="checkbox" value="a" bind:group={v3} />
<input class="e" type="checkbox" value="b" bind:group={v3} />
<input class="e" type="radio" value="a" bind:group={v4} />
<input class="e" type="radio" value="b" bind:group={v4} />
<input class="e" type="radio" name="s" value="c" bind:group={v5} />
<input class="e" type="radio" name="s" value="d" bind:group={v5} />
<input class="e" type="checkbox" bind:group={v6} />
<input class="e" type="checkbox" value="" bind:group={v7} />

<script>
	let v0 = $state.raw(undefined);
	let v1 = $state.raw(null);
	let v2 = $state.raw("c");
	let v3 = $state.raw(1);

	export const get = () => [v0, v1, v2, v3];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
	}
</script>

<div class="e" contenteditable bind:textContent={v0}>a<b>b{v3}</b></div>
<div class="e" contenteditable bind:innerHTML={v1}>a & <b>b</b></div>
<div class="e" contenteditable bind:textContent={v2}></div>

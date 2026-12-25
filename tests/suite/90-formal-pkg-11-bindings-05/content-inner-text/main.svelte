<script>
	import './setup.js';
	let v0 = $state.raw("a <i>");
	let v1 = $state.raw(undefined);
	let v2 = $state.raw(1);

	export const get = () => [v0, v1, v2];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<div class="e" contenteditable bind:innerText={v0}></div>
<div class="e" contenteditable bind:innerText={v1}>b {v2}<i title={v2}>c{v2}</i></div>

<script>
	let v0 = $state.raw("a <i>");
	let v1 = $state.raw("x <b>y</b>");

	export const get = () => [v0, v1];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<div class="e" contenteditable bind:textContent={v0}>child <u>u</u></div>
<div class="e" contenteditable="true" bind:innerHTML={v1}>child</div>

<svelte:options customRenderer="./renderer.js" />
<script>
	let v = $state(null);
	export function set(value) { v = value; }
</script>
<box a={v}></box>

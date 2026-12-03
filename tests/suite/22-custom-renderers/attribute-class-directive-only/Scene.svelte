<svelte:options customRenderer="./renderer.js" />
<script>
	let active = $state(false);
	let cls = $state(undefined);
	export function toggle() { active = !active; }
	export function setClass(v) { cls = v; }
</script>
<box class:active></box>
<box class={cls} class:active></box>

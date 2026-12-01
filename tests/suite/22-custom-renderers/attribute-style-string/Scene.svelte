<svelte:options customRenderer="./renderer.js" />
<script>
	let w = $state(1);
	let on = $state(true);
	export function update() { w = 2; on = false; }
</script>
<box style="color: red" style:width="{w}px" style:--size={w}></box>
<box style={on ? 'a: b' : undefined}></box>

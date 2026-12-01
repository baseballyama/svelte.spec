<svelte:options customRenderer="./renderer.js" />
<script>
	let on = $state(true);
	export function off() { on = false; }
</script>
<box class="a" class:b={on} class:c={!on}></box>
<box class={['x', on && 'y', { z: on }]}></box>
<box class={on ? 'p' : null}></box>
<box class="s">styled</box>
<style>.s { color: red; }</style>

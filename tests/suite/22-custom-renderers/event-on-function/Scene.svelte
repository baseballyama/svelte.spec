<svelte:options customRenderer="./renderer.js" />
<script>
	import { on } from 'svelte/events';
	let show = $state(true);
	export function hide() { show = false; }
	function handler(...args) { console.log(this.name, ...args); }
</script>
{#if show}
	<box {@attach (el) => on(el, 'foo', handler, { capture: true })}></box>
{/if}

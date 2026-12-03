<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v = {} } = $props();
	let color = $state(v.color);
	export const api = { hydrate, mount, unmount, flushSync, Self };
	export function set(c) {
		color = c;
	}
</script>

<p id="whole" style={v.style}>a</p>
<p id="parts" style="color: {v.color}; background: {v.color};">b</p>
<p id="combined" style={v.style} style:color={v.color}>c</p>
<p id="directive" style:color={v.color} style:--custom={v.color}>d</p>
<p id="removed" style={v.removed}>e</p>
<p id="state" style:color={color}>f</p>

<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { text = 'x'.repeat(70000) } = $props();
	let value = $state(text);
	export const api = { hydrate, unmount, flushSync, Self };
	export function set(v) {
		value = v;
	}
</script>

<p id="only">{value}</p>
<p id="first">{value}<b>b</b></p>
<p id="after"><b>b</b>{value}</p>
<div id="block">{#if value}{value}{/if}</div>

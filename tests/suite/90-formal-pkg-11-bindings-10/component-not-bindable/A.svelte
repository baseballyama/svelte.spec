<script>
	import { onDestroy } from 'svelte';
	import { child } from './page.js';

	let { x, y, z, w } = $props();
	export const id = {};
	Object.assign(child, { name: 'A', id, props: [{ get: () => x }, { get: () => y }, { get: () => z, set: (v) => (z = v) }, { get: () => w, set: (v) => (w = v) }] });
	onDestroy(() => child.id === id && (child.name = null));
</script>

<b data-text="x">{#if true}{x}{/if}</b>
<b data-text="y">{#if true}{y}{/if}</b>
<b data-text="z">{#if true}{z}{/if}</b>
<b data-text="w">{#if true}{w}{/if}</b>

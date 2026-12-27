<script>
	import { onDestroy } from 'svelte';
	import { child } from './page.js';

	let { z = $bindable(), y = $bindable(), x = $bindable() } = $props();
	export const id = {};
	Object.assign(child, { name: 'B', id, props: [{ get: () => z, set: (v) => (z = v) }, { get: () => y, set: (v) => (y = v) }, { get: () => x, set: (v) => (x = v) }] });
	onDestroy(() => child.id === id && (child.name = null));
</script>

<b data-text="z">{#if true}{z}{/if}</b>
<b data-text="y">{#if true}{y}{/if}</b>
<b data-text="x">{#if true}{x}{/if}</b>

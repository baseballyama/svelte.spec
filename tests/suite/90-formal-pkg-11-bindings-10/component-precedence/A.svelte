<script>
	import { onDestroy } from 'svelte';
	import { child } from './page.js';

	let { x = $bindable(), y = $bindable(), z } = $props();
	export const id = {};
	Object.assign(child, { name: 'A', id, props: [{ get: () => x, set: (v) => (x = v) }, { get: () => y, set: (v) => (y = v) }, { get: () => z }] });
	onDestroy(() => child.id === id && (child.name = null));
</script>

<b data-text="x">{#if true}{x}{/if}</b>
<b data-text="y">{#if true}{y}{/if}</b>
<b data-text="z">{#if true}{z}{/if}</b>

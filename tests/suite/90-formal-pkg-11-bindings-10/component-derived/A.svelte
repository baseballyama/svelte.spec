<script>
	import { onDestroy } from 'svelte';
	import { child } from './page.js';

	let { x = $bindable() } = $props();
	export const id = {};
	Object.assign(child, { name: 'A', id, props: [{ get: () => x, set: (v) => (x = v) }] });
	onDestroy(() => child.id === id && (child.name = null));
</script>

<b data-text="x">{#if true}{x}{/if}</b>

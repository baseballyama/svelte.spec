<script>
	import { page, child } from './page.js';
	import { onDestroy } from 'svelte';

	let { inner = false, x = $bindable() } = $props();
	export const id = {};

	let s0 = $state(1);
	let s1 = $state();
	export const used = { page, child };

	if (inner) {
		Object.assign(child, { name: 'Self', id, props: [{ get: () => x, set: (v) => (x = v) }] });
		onDestroy(() => child.id === id && (child.name = null));
	} else {
		Object.assign(page, {
			watch: [() => s0, () => s1],
			run: [
				() => { s0 = 3; }
			]
		});
	}
</script>

{#if inner}
	<b data-text="x">{#if true}{x}{/if}</b>
{:else}
	<b data-text="parent">{#if true}{s0}{/if}</b>
	<svelte:self inner
		bind:x={s0}
		bind:this={s1}
	/>
{/if}

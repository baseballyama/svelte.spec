<script>
	import Child from './Child.svelte';
	let p = $state(Promise.resolve(1));
</script>

{#if true}{@const a = 1}{a}{:else if false}{@const b = 1}{b}{:else}{@const c = 1}{c}{/if}
{#each [1] as x}{@const d = x}{d}{:else}{@const e = 1}{e}{/each}
{#await p}{@const f = 1}{f}{:then v}{@const g = v}{g}{:catch err}{@const h = err}{h}{/await}
{#key p}{@const i = 1}{i}{/key}
{#snippet s()}{@const j = 1}{j}{/snippet}
<Child>{@const k = 1}{k}</Child>
<svelte:component this={Child}>{@const l = 1}{l}</svelte:component>
<svelte:boundary>{@const m = 1}{m}</svelte:boundary>

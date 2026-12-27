<script>
	import { fade } from 'svelte/transition';
	import { flip } from 'svelte/animate';
	let v = $state(''), g = $state([]), el = $state(), w = $state(0);
	const use = (n, p) => {};
</script>

<input bind:value={v} bind:this={el} use:use={1} class:a={v} class:v />
<input type="checkbox" value="1" bind:group={g} />
<div bind:clientWidth={w} style:color="red" style:--x|important={v} in:fade={{ duration: 1 }} out:fade|global></div>
<input bind:value={() => v, (x) => (v = x)} />
{#each g as x (x)}<p animate:flip transition:fade|local>{x}</p>{/each}

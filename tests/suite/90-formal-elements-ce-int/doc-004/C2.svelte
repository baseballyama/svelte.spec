<svelte:options customElement={{ tag: 'ce-ci-d004-2', shadow: 'open' }} />

<script>
	import { onMount } from 'svelte';
	let i;
	onMount(() => {
		const r = i.getRootNode();
		const host = r instanceof ShadowRoot ? r : document.head;
		(globalThis.__ceIntLog ??= []).push([2, host.querySelectorAll('style').length]);
	});
</script>

<i bind:this={i}>2</i>

<style>
	i {
		color: blue;
	}
	:global(.o-004-0-2) {
		color: rgb(3, 0, 0);
	}
	:global(.o-004-1-2) {
		color: rgb(3, 0, 0);
	}
</style>

<svelte:options customElement={{ tag: 'ce-ci-d001-1', shadow: 'none' }} />

<script>
	import { onMount } from 'svelte';
	let i;
	onMount(() => {
		const r = i.getRootNode();
		const host = r instanceof ShadowRoot ? r : document.head;
		(globalThis.__ceIntLog ??= []).push([1, host.querySelectorAll('style').length]);
	});
</script>

<i bind:this={i}>1</i>

<style>
	i {
		color: blue;
	}
	:global(.o-001-0-1) {
		color: rgb(2, 0, 0);
	}
</style>

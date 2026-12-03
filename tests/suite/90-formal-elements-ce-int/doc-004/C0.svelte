<svelte:options customElement={{ tag: 'ce-ci-d004-0', shadow: 'none' }} />

<script>
	import { onMount } from 'svelte';
	let i;
	onMount(() => {
		const r = i.getRootNode();
		const host = r instanceof ShadowRoot ? r : document.head;
		(globalThis.__ceIntLog ??= []).push([0, host.querySelectorAll('style').length]);
	});
</script>

<i bind:this={i}>0</i>

<style>
	i {
		color: blue;
	}
	:global(.o-004-0-1) {
		color: rgb(1, 0, 0);
	}
	:global(.o-004-0-2) {
		color: rgb(1, 0, 0);
	}
</style>

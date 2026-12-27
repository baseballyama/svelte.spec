<script>
	import Child from './Child.svelte';

	let show = $state(true);
	let count = $state(0);

	const fade = () => ({ duration: 100, css: (t) => `opacity: ${t}` });
</script>

{#if show}<p out:fade><Child {count} hide={() => (show = false)} /></p>{/if}
<button onclick={() => count++}>count</button>

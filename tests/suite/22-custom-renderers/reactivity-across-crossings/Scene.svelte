<svelte:options customRenderer="./renderer.js" />
<script>
	import Dom from './Dom.svelte';
	let { n } = $props();
	let m = $state(10);
</script>
<box onclick={() => m++}>{n}<Dom {n} {m} /></box>

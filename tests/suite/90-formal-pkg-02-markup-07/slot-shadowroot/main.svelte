<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<div shadowrootmode="open"><slot name="{s}" className="a"></slot>{#if s}<b><slot /></b>{/if}</div>

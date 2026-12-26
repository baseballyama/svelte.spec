<script>
	import C0 from './C0.svelte';
</script>

<div><p><b></b></p><C0 /><q></q></div>

<style>
	:root { border-top-style: dotted; z-index: 1; }
	:root:has(p b) { border-right-style: dotted; z-index: 2; }
	:global(:root:has(p b)) { border-bottom-style: dotted; z-index: 3; }
	:root p { border-left-style: dotted; z-index: 4; }
	:root:global(.zz) p { float: left; z-index: 5; }
	:root:global(:not(.zz)) p { clear: both; z-index: 6; }
	:root:has(q) p { position: relative; z-index: 7; }
	:root:has(p):has(q) > :global(body) { table-layout: fixed; z-index: 8; }
	:root { p { vertical-align: top; z-index: 9; } :global(p) { margin-top: 3px; z-index: 10; } }
</style>

<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<section><C0><p></p></C0><b><C1><i></i></C1></b><u></u></section>

<style>
	:root:has(p) { border-top-style: dotted; z-index: 1; }
	:root:has(b i) u { border-right-style: dotted; z-index: 2; }
	:root:has(b > :global(i)) { border-bottom-style: dotted; z-index: 3; }
	:root:has(section u) { border-left-style: dotted; z-index: 4; }
	:root:not(:has(p)) u { float: left; z-index: 5; }
</style>

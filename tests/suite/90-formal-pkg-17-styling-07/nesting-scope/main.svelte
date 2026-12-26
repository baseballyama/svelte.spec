<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

<p class="a"><b></b></p>
<p><C0 /></p>
<C1 />
<C2><p class="a"></p></C2>
<C3 />

<style>
	p {
		&.a { border-top-style: dotted; z-index: 1; }
		&:not(.a) { border-right-style: dotted; z-index: 2; }
		& b { border-bottom-style: dotted; z-index: 3; }
		& { border-left-style: dotted; z-index: 4; }
		:global(div) & { float: left; z-index: 5; }
	}
	:global(.c) {
		&.a { clear: both; z-index: 6; }
		& { position: relative; z-index: 7; }
	}
	p, :global(.c) {
		&.a { table-layout: fixed; z-index: 8; }
	}
</style>

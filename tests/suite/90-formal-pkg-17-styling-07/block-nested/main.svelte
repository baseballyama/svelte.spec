<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

<div class="x"><p></p><C0 /></div>
<div><C1 /></div>
<C2 />
<C3><p></p></C3>

<style>
	div {
		:global.x { border-top-style: dotted; z-index: 1; }
		:global.x p { border-right-style: dotted; z-index: 2; }
		:global { p { border-bottom-style: dotted; z-index: 3; } &.x { border-left-style: dotted; z-index: 4; } }
		:global p { float: left; z-index: 5; }
		:global.x > .a { clear: both; z-index: 6; }
		:global.a, :global.x > p { i { position: relative; z-index: 7; } & { table-layout: fixed; z-index: 8; } }
		p { :global { & { vertical-align: top; z-index: 9; } } }
	}
</style>

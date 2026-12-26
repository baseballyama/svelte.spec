<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div><p></p><C0 /></div>
<C1 />

<style>
	:global {
		:global {
			html { border-top-style: dotted; z-index: 1; }
			p { border-right-style: dotted; z-index: 2; }
			div > .a { border-bottom-style: dotted; z-index: 3; }
		}
		@media all {
			:global { i { border-left-style: dotted; z-index: 4; } }
		}
		p {
			:global { i { float: left; z-index: 5; } }
			:global.a { clear: both; z-index: 6; }
		}
		div :global { p { position: relative; z-index: 7; } }
		div :global(p) { table-layout: fixed; z-index: 8; }
	}
	div :global {
		:global { p { vertical-align: top; z-index: 9; } }
		:global(.a) { i { margin-top: 3px; z-index: 10; } }
	}
</style>

<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

<div><p></p><C0 /></div>
<C1 />
<C2><p><C3 /></p><q>{@html "<i></i>"}</q></C2>
<div class="a"><p><q><i></i></q></p></div>

<style>
	div :global {
		p { border-top-style: dotted; z-index: 1; }
		& > p { border-right-style: dotted; z-index: 2; }
		&.a { border-bottom-style: dotted; z-index: 3; }
		.a { i { border-left-style: dotted; z-index: 4; } }
	}
	p :global, q :global { i { float: left; z-index: 5; } }
	div p :global { i { clear: both; z-index: 6; } }
	.zz :global { p { position: relative; z-index: 7; } }
</style>

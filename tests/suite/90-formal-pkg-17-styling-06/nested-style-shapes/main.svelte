<script>
	import Card from './Card.svelte';
	const yes = Date.now() > 0;
</script>

{#snippet s()}<style class="a">em { top: 0 }</style>{/snippet}
<div>{@render s()}{#if yes}<style class="b">em { top: 0 }</style>{/if}</div>
<Card><style class="c">em { top: 0 }</style><p>x</p></Card>
<h1 class="probe">x</h1>

<style>
	div { .a { border-top-style: dotted; } }
	:is(style, q).b { border-right-style: dotted; }
	:global(.card) style:not(.x) { border-bottom-style: dotted; }
	style:has(p) { border-left-style: dotted; }
	.probe { outline-style: dotted; }
</style>

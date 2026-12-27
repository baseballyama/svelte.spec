<script>
	import C from './C.svelte';

	let { a, b, ...rest } = $props();
	let on = $state(false);
</script>

{#snippet row()}<i class="r">1</i>{/snippet}
<ul class={a ? 'x' : 'y'} title={a && 'z'}><li class={['l', on && 'm', { n: on }]}>{@render row()}</li></ul>
<ol class="o" class:p={on}>{#if a}<li>1</li>{:else}<b>2</b>{/if}<u>3</u></ol>
<div style:color="red"><C {a} {row}><em>4</em></C></div>
<section>{#each [1, 2] as n}<s>{n}</s>{/each}{@html b}</section>
<button {...rest} onclick={() => (on = !on)}>5</button>

<style>
	.x, .y, .w { top: 0 }
	[title='z'], [title='false'], [title='v'] { top: 1px }
	.l, .m, .n, .k { top: 2px }
	ul .r, li > i, ol .r, div i, section i { top: 3px }
	.o.p, .o.q { top: 4px }
	li + u, b + u, li + b, u + li { top: 5px }
	div > em, div + em, s + s, s + ul { top: 6px }
	button.any, section.any { top: 7px }
</style>

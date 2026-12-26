<script>
	import Card from './Card.svelte';
	const yes = Date.now() > 0;
</script>

{#snippet s()}<i class="a">x</i>{/snippet}
<p class="a">{@render s()}</p>
<Card>{#each [1, 2] as _}<b>x</b>{/each}{@render s()}</Card>
{#if yes}<u>x</u>{/if}
<h1 class="probe">x</h1>

<style>
	p { border-top-style: dotted; }
	i { border-right-style: dotted; }
	.a { border-bottom-style: dotted; }
	p > .a { border-left-style: dotted; }
	b { float: left; }
	u { clear: both; }
	b + i { position: relative; }
	.probe { outline-style: dotted; }
</style>

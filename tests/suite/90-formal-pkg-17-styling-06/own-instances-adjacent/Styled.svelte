<script>
	import Card from './Card.svelte';
</script>

<p class="a"><i>x</i></p>
<Card><b>x</b></Card>
{#each [1, 2] as _}<u>x</u>{/each}
<h1 class="probe">x</h1>

<style>
	p { border-top-style: dotted; }
	.a > i { border-right-style: dotted; }
	b { border-bottom-style: dotted; }
	p ~ u { border-left-style: dotted; }
	u + u { float: left; }
	u + p { clear: both; }
	u ~ .a { position: relative; }
	.probe { outline-style: dotted; }
</style>

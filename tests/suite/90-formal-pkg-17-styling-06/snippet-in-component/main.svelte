<script>
	import Row from './Row.svelte';
</script>

{#snippet item()}<i>x</i>{/snippet}
<div><Row row={item}><b>x</b></Row></div>
<q><Row>{#snippet row()}<u>x</u>{/snippet}<s>x</s></Row></q>
<h1 class="probe">x</h1>

<style>
	div i { border-top-style: dotted; }
	div > b { border-right-style: dotted; }
	q u { border-bottom-style: dotted; }
	q s { border-left-style: dotted; }
	:global(.list) i { float: left; }
	:global(.list) u { clear: both; }
	q i { position: relative; }
	div u { table-layout: fixed; }
	:global(.list) > i { vertical-align: top; }
	.probe { outline-style: dotted; }
</style>

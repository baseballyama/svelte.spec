<script>
	import Card from './Card.svelte';
</script>

<div><Card><b class="a">x</b></Card>{@html '<i><b>x</b></i>'}</div>
<p>x</p>
<h1 class="probe">x</h1>

<style>
	.card { & b { border-top-style: dotted; } i { border-right-style: dotted; } border-bottom-style: dotted; }
	div { .title { border-left-style: dotted; } b { float: left; } }
	b:is(.card, .a) { clear: both; }
	div:has(i) { position: relative; }
	i b:not(.x) { table-layout: fixed; }
	.title:not(.a) + b { vertical-align: top; }
	div:not(.card) { z-index: 3; }
	.probe { outline-style: dotted; }
</style>

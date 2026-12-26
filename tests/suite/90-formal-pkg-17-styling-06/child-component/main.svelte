<script>
	import Card from './Card.svelte';
	import Lone from './Lone.svelte';
</script>

<div><Card><b>x</b></Card></div>
<Lone></Lone>
<p>x</p>
<h1 class="probe">x</h1>

<style>
	em { border-top-style: dotted; }
	.card { border-right-style: dotted; }
	div > em, p { border-bottom-style: dotted; }
	.a > p { border-left-style: dotted; }
	div { float: left; }
	:global(.card) b { clear: both; }
	:global(.card) > b { position: relative; }
	:global(em) > b { table-layout: fixed; }
	.probe { outline-style: dotted; }
</style>

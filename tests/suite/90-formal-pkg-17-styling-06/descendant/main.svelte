<script>
	import Card from './Card.svelte';
	const yes = Date.now() > 0;
</script>

<div>{#if yes}<Card>{#each [1, 2] as _}<p><b>x</b></p>{/each}</Card>{:else}<q><i>x</i></q>{/if}</div>
<h1 class="probe">x</h1>

<style>
	div > p { border-top-style: dotted; }
	div b { border-right-style: dotted; }
	div p > b { border-bottom-style: dotted; }
	div > q > i { border-left-style: dotted; }
	div > b { float: left; }
	div > i { clear: both; }
	p p { position: relative; }
	q b { table-layout: fixed; }
	.probe { outline-style: dotted; }
</style>

<script>
	import Bare from './Bare.svelte';
</script>

{#snippet s()}<i>x</i><u>x</u>{/snippet}
<div><p>x</p>{@render s()}<b>x</b></div>
<q><p>x</p><Bare><kbd>x</kbd></Bare><b>x</b></q>
<h1 class="probe">x</h1>

<style>
	p + i { border-top-style: dotted; }
	u + b { border-right-style: dotted; }
	p + b { border-bottom-style: dotted; }
	p + kbd { border-left-style: dotted; }
	kbd + b { float: left; }
	i ~ b { clear: both; }
	i + b { position: relative; }
	p + u { table-layout: fixed; }
	kbd + p { vertical-align: top; }
	.probe { outline-style: dotted; }
</style>

<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<div><p></p><C0 />{@html "<p></p>"}</div>
<C1><p></p><section><p></p></section></C1>
<C2 />
<div><C3><p></p></C3></div>
<div><section><p></p></section></div>
<C4 />
<p></p>

<style>
	div p { border-top-style: dotted; z-index: 1; }
	div > p { border-right-style: dotted; z-index: 2; }
	section p { border-bottom-style: dotted; z-index: 3; }
	div section p { border-left-style: dotted; z-index: 4; }
	div + p { float: left; z-index: 5; }
	div section > p { clear: both; z-index: 6; }
</style>

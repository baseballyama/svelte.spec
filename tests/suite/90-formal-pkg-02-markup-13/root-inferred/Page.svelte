<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import D from './D.svelte';
	import E from './E.svelte';
	import F from './F.svelte';
	import G from './G.svelte';
	import H from './H.svelte';
	import Child from './Child.svelte';
	let { on } = $props();
</script><A {on} /><B {on} /><C {on} /><D {on} /><E {on} /><F {on} /><G /><H {on} /><Child><g></g>t<rect></rect></Child><Child><g></g><foo></foo></Child>{#snippet s()}<mi>x</mi><mo></mo>{/snippet}{@render s()}
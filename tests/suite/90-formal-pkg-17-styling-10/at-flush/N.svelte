<svelte:options css="injected" />

<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import E from './E.svelte';
	import F from './F.svelte';
</script>

<section><A><B /></A><C /><E><F /></E></section>

<style> section { column-count: 2; } </style>

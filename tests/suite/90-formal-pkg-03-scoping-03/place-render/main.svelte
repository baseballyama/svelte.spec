<script>
	import { x } from './x.js';
	import Foo from './Foo.svelte';
	const a = $state(1);
	let o = $state({});
</script>

{#snippet s(p)}{p}{/snippet}{@render s(a = 2)}

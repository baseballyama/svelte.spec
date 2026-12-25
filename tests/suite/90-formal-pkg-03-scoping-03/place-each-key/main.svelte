<script>
	import { x } from './x.js';
	import Foo from './Foo.svelte';
	const a = $state(1);
	let o = $state({});
</script>

{#each [1] as c (c + (a = 2))}{c}{/each}

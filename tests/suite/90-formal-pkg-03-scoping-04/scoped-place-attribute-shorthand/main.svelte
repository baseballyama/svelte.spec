<script>
	import { writable } from 'svelte/store';
	import Foo from './Foo.svelte';
	const a = writable(1);
</script>

{#each [1] as a}<Foo {$a} />{/each}

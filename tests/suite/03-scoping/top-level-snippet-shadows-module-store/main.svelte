<script module>
	import { writable } from 'svelte/store';
	const foo = writable(1);
</script>

<script>
	const value = $foo;
</script>

{#snippet foo()}<b>snippet {value}</b>{/snippet}

<p>{value}</p>
{@render foo()}

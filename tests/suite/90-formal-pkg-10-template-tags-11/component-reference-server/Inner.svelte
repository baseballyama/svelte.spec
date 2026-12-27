<script>
	import C_children_a from './C_children_a.svelte';
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

<section><C_children_a>{@const [x] = [n + 1]}{x}{#snippet a()}{#if n}{x}{/if}{/snippet}</C_children_a></section>

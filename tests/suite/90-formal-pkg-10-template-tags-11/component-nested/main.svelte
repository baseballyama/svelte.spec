<script>
	import C_a_children from './C_a_children.svelte';
	const initial = (value) => value;
	let n = $state(initial(1));
	const steps = [
		() => { n = 2; },
	];
	let step = 0;
</script>

<section><C_a_children>{@const x = n + 1}<C_a_children>{#snippet a()}<p>{x}{y}</p>{@const y = x * 2}{/snippet}{x}</C_a_children>{#snippet a()}{n === 5 ? x : 'a'}{/snippet}</C_a_children></section>
<button onclick={() => steps[step++]()}>next</button>

<script>
	import C_a_children from './C_a_children.svelte';
	const initial = (value) => value;
	let n = $state(initial(1));
	let xs = $state(initial([3, 4]));
	let v = $state(initial('v'));
	const steps = [
		() => { n = 2; },
		() => { xs = [5, 4, 1]; },
		() => { xs = [5]; n = 3; },
		() => { n = 1; v = 'w'; },
	];
	let step = 0;
</script>

<section>{#if n !== 3}{v}{@const v = n * 10}{#each xs as x, i}<li>{w}{v}</li>{@const w = x * v + i}{#if w !== 41}{@const v = 'big' + w}<b>{v}</b>{/if}{/each}{v}{:else}{@const v = 'else' + n}{v}{/if}{v}<C_a_children>{t}{@const t = n + 1}{#snippet a()}{@const t = 'a' + n}{t}{/snippet}</C_a_children><svelte:boundary>{t[0]}{@const t = [n, v]}{t[1]}</svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>

<script>
	import * as ns from './x.js';
	const o = $state({ a: 1 });
	let items = $state([{ a: 1 }]);
	let { box } = $props();
</script>

<button onclick={() => (o.a = 2)}>x</button>
<input bind:value={o.a} />
{#each items as item}
	<button onclick={() => item.a++}>x</button>
{/each}
{#snippet s(p)}
	<button onclick={() => (p.a = 2)}>x</button>
{/snippet}
<button onclick={() => (ns.x.y = 1)}>x</button>

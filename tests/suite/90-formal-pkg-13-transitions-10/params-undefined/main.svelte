<script>
	import { State } from './trace.svelte.js';

	export const g = new State();

	// an effect of the flush, which runs before the animations start
	$effect(() => g.effect());
</script>

<ul>
	{#each g.keys as key (key)}
		<svelte:element
			this={'li'}
			data-key={key}
			animate:g.fn
			onintrostart={g.event}
			onintroend={g.event}
			onoutrostart={g.event}
			onoutroend={g.event}
		>{key}</svelte:element>
	{/each}
</ul>

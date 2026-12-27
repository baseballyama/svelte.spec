<script>
	import { State, play } from './trace.svelte.js';

	export const g = new State();

	// an effect of the flush, which runs before the animations start
	$effect(() => g.effect());
</script>

<ul>
	{#each g.keys as key (key)}
		<li
			data-key={key}
			in:play={{ delay: 0, duration: 256 }}
			out:play={{ delay: 0, duration: 128 }}
			animate:g.fn
			onintrostart={g.event}
			onintroend={g.event}
			onoutrostart={g.event}
			onoutroend={g.event}
		>{key}</li>
	{/each}
</ul>

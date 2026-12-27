<script>
	import { State, play } from './trace.svelte.js';

	export const g = new State();

	/** @type {Record<number, string>} */
	const styles = {
		2: "position: relative; width: 77px",
		3: "transform: rotate(3deg)",
		4: "height: 5px; transform: scale(2) rotate(3deg)",
		6: "position: sticky; transform: rotate(3deg)"
	};

	// an effect of the flush, which runs before the animations start
	$effect(() => g.effect());
</script>

<ul>
	{#each g.keys as key (key)}
		<li
			data-key={key}
			style={styles[key]}
			out:play={{ delay: 0, duration: 128 }}
			animate:g.fn
			onintrostart={g.event}
			onintroend={g.event}
			onoutrostart={g.event}
			onoutroend={g.event}
		>{key}</li>
	{/each}
</ul>

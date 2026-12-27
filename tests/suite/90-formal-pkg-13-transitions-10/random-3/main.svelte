<script>
	import { State, play } from './trace.svelte.js';

	export const g = new State();

	/** @type {Record<number, string>} */
	const styles = {
		1: "width: 44px; height: 6px",
		2: "position: absolute; width: 44px; height: 6px",
		3: "width: 44px",
		4: "position: absolute; width: 44px; height: 6px; transform: scale(2)",
		5: "height: 6px",
		6: "width: 44px"
	};

	// an effect of the flush, which runs before the animations start
	$effect(() => g.effect());
</script>

<ul>
	{#each g.keys as key (key)}
		<li
			data-key={key}
			style={styles[key]}
			out:play={{ delay: 32, duration: 128 }}
			animate:g.fn={g.par(key)}
			onintrostart={g.event}
			onintroend={g.event}
			onoutrostart={g.event}
			onoutroend={g.event}
		>{key}</li>
	{/each}
</ul>
